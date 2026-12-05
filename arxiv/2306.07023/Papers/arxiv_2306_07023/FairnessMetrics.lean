module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Borges, Otto Sahlgrens, Sami
   Koivunen, Kostas Stefanidis, Thomas Olsson, Arto Laitinen, "Computational Team Assembly with
   Fairness Constraints", arXiv:2306.07023, https://arxiv.org/abs/2306.07023. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07023.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Properties and Trade-Offs of the Five Team-Assembly Fairness Objectives

This module proves exact identities, sharp range bounds, zero/extremal characterizations, scaling
and symmetry laws, quantitative coupling trade-offs between objectives, and the Section 5
Freelancer uniform-cost formulas for the five objectives from Section 4 (`sec:prob`, Equations 1–6)
of *Computational Team Assembly with Fairness Constraints* (`arXiv:2306.07023`).

## Main results

* Variance identities, zero-characterizations, and sharp upper bounds for `workload` (Equation 2)
  and `expertise` (Equation 3).
* Unit-interval bounds `[0, 1]`, extremal characterizations, odd-team lower bound (`1 / |T|`), and
  attribute-flip symmetries for `representation` (Equation 4) and `costDiff` (Equation 6).
* Scaling homogeneity of `teamCost`, `workload`, and `expertise`, and strict scale-invariance of
  `representation` and `costDiff`.
* `Papers.arxiv_2306_07023.CandidatePool.abs_costDiff_sub_representation_le`: the quantitative
  trade-off inequality
  `|CostDiff(T, A, P) - Representation(T, A)| ≤ |T| * Workload(T, P) / Cost(T, P)`,
  yielding exact equality `CostDiff = Representation` at zero workload and the odd-team fairness
  impossibility theorem `not_workload_zero_and_costDiff_zero_of_odd`.
* Section 5 Freelancer uniform-cost product formulas (`memberCost_ofUniformSkillCost`,
  `teamCost_ofUniformSkillCost`).
-/

public section

namespace Papers.arxiv_2306_07023

namespace CandidatePool

universe u v

/-! ### Private variance helpers -/

private lemma sum_sq_sub_mean {α : Type*} (s : Finset α) (f : α → ℝ) (hs : s.Nonempty) :
    ∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2 =
      (∑ x ∈ s, f x ^ 2) - (∑ x ∈ s, f x) ^ 2 / (s.card : ℝ) := by
  set S : ℝ := ∑ y ∈ s, f y
  set n : ℝ := (s.card : ℝ)
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr hs.card_ne_zero
  have hexpand : ∀ x ∈ s, (f x - S / n) ^ 2 = f x ^ 2 - 2 * (S / n) * f x + (S / n) ^ 2 := by
    intro x _; ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  field_simp [hn]
  ring

private lemma sum_sq_sub_mean_eq_zero_iff {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2 = 0 ↔
      ∀ x ∈ s, f x = (∑ y ∈ s, f y) / (s.card : ℝ) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun x _ ↦ sq_nonneg _)]
  constructor
  · intro h x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h x hx))
  · intro h x hx
    rw [h x hx, sub_self, zero_pow two_ne_zero]

private lemma sqrt_variance_le_of_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) :
    Real.sqrt ((1 / (s.card : ℝ)) *
      ∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2) ≤
      (Real.sqrt ((s.card : ℝ) - 1) / (s.card : ℝ)) * ∑ x ∈ s, f x := by
  set S : ℝ := ∑ x ∈ s, f x
  set n : ℝ := (s.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hn_ge_one : 1 ≤ n := by
    change (1 : ℝ) ≤ (s.card : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs.card_ne_zero
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg hf
  have hsum_sq : ∑ x ∈ s, f x ^ 2 ≤ S ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg hf
  have hvar :
      (1 / n) * ∑ x ∈ s, (f x - S / n) ^ 2 ≤ ((n - 1) / n ^ 2) * S ^ 2 := by
    rw [sum_sq_sub_mean s f hs]
    have hstep : (1 / n) * ((∑ x ∈ s, f x ^ 2) - S ^ 2 / n) ≤ (1 / n) * (S ^ 2 - S ^ 2 / n) := by
      gcongr
    have halg : (1 / n) * (S ^ 2 - S ^ 2 / n) = ((n - 1) / n ^ 2) * S ^ 2 := by
      field_simp [hn_pos.ne']
    exact hstep.trans_eq halg
  have hsqrt :
      Real.sqrt ((1 / n) * ∑ x ∈ s, (f x - S / n) ^ 2) ≤
        Real.sqrt (((n - 1) / n ^ 2) * S ^ 2) :=
    Real.sqrt_le_sqrt hvar
  have hrhs :
      Real.sqrt (((n - 1) / n ^ 2) * S ^ 2) = (Real.sqrt (n - 1) / n) * S := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by linarith),
      Real.sqrt_sq hn_pos.le, Real.sqrt_sq hS_nonneg]
  exact hsqrt.trans_eq hrhs

/-! ### Workload Uneven Distribution (Equation 2) -/

section WorkloadAndExpertise

variable {Skill : Type u} {Candidate : Type v} [DecidableEq Skill]
  (I : CandidatePool Skill Candidate)

/-- Parallel-axis (König–Huygens) identity for `workload` (`main.tex:150`, Equation 2):
`Workload(T, P)² = (1 / |T|) ∑_{u ∈ T} memberCost(u, P)² - (Cost(T, P) / |T|)²`. -/
theorem workload_sq_eq_second_moment_sub_sq_mean {T : Finset Candidate} (hT : T.Nonempty)
    (P : Finset Skill) :
    I.workload T P ^ 2 =
      (1 / (T.card : ℝ)) * (∑ u ∈ T, I.memberCost u P ^ 2) -
        (I.teamCost T P / (T.card : ℝ)) ^ 2 := by
  have hn : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [I.workload_sq, I.teamCost_eq_sum_memberCost, sum_sq_sub_mean T (fun u ↦ I.memberCost u P) hT]
  field_simp [hn]

/-- For a nonempty team `T`, `Workload(T, P) = 0` iff every member incurs the exact average
member cost `Cost(T, P) / |T|`. -/
theorem workload_eq_zero_iff {T : Finset Candidate} (hT : T.Nonempty) (P : Finset Skill) :
    I.workload T P = 0 ↔ ∀ u ∈ T, I.memberCost u P = I.teamCost T P / (T.card : ℝ) := by
  have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  constructor
  · intro hw
    have hsq : I.workload T P ^ 2 = 0 := by rw [hw, zero_pow two_ne_zero]
    rw [I.workload_sq] at hsq
    have hsum :
        ∑ u ∈ T, (I.memberCost u P - I.teamCost T P / (T.card : ℝ)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hsq with hinv | hsum
      · exfalso; exact (one_div_pos.mpr hn_pos).ne' hinv
      · exact hsum
    rw [I.teamCost_eq_sum_memberCost] at hsum ⊢
    exact (sum_sq_sub_mean_eq_zero_iff T (fun u ↦ I.memberCost u P)).mp hsum
  · intro hall
    have hsq : I.workload T P ^ 2 = 0 := by
      rw [I.workload_sq, Finset.sum_eq_zero (fun u hu ↦ by rw [hall u hu, sub_self]; ring),
        mul_zero]
    exact sq_eq_zero_iff.mp hsq

/-- For a nonempty team `T`, `Workload(T, P) = 0` iff all team members incur equal project
costs. -/
theorem workload_eq_zero_iff_pairwise_eq {T : Finset Candidate} (hT : T.Nonempty)
    (P : Finset Skill) :
    I.workload T P = 0 ↔ ∀ u ∈ T, ∀ v ∈ T, I.memberCost u P = I.memberCost v P := by
  rw [I.workload_eq_zero_iff hT]
  constructor
  · intro h u hu v hv
    rw [h u hu, h v hv]
  · intro h u hu
    have hsum : I.teamCost T P = (T.card : ℝ) * I.memberCost u P := by
      rw [I.teamCost_eq_sum_memberCost,
        Finset.sum_congr rfl (fun v hv ↦ (h u hu v hv).symm), Finset.sum_const, nsmul_eq_mul]
    have hn : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
    rw [hsum, mul_div_cancel_left₀ _ hn]

/-- Sharp upper bound for `workload`: for any nonempty team `T`,
`Workload(T, P) ≤ (√(|T| - 1) / |T|) * Cost(T, P)`. -/
theorem workload_le_sqrt_card_sub_one_div_card_mul_teamCost {T : Finset Candidate}
    (hT : T.Nonempty) (P : Finset Skill) :
    I.workload T P ≤ (Real.sqrt ((T.card : ℝ) - 1) / (T.card : ℝ)) * I.teamCost T P := by
  have hsq_eq : I.workload T P =
      Real.sqrt ((1 / (T.card : ℝ)) *
        ∑ u ∈ T, (I.memberCost u P - (∑ v ∈ T, I.memberCost v P) / (T.card : ℝ)) ^ 2) := by
    rw [← I.teamCost_eq_sum_memberCost, ← I.workload_sq, Real.sqrt_sq (I.workload_nonneg T P)]
  rw [hsq_eq, I.teamCost_eq_sum_memberCost]
  exact sqrt_variance_le_of_nonneg T (fun u ↦ I.memberCost u P) hT
    (fun u _ ↦ I.memberCost_nonneg u P)

/-- Sharpness of the workload upper bound: equality holds whenever all project cost is
concentrated on a single team member `u₀ ∈ T`. -/
theorem workload_eq_upper_bound_of_single_contributor {T : Finset Candidate} {u₀ : Candidate}
    (hu₀ : u₀ ∈ T) (P : Finset Skill)
    (hzero : ∀ u ∈ T, u ≠ u₀ → I.memberCost u P = 0) :
    I.workload T P = (Real.sqrt ((T.card : ℝ) - 1) / (T.card : ℝ)) * I.teamCost T P := by
  have hT : T.Nonempty := ⟨u₀, hu₀⟩
  have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hn_ge_one : (1 : ℝ) ≤ T.card := by exact_mod_cast Nat.succ_le_of_lt hT.card_pos
  have hcost : I.teamCost T P = I.memberCost u₀ P := by
    rw [I.teamCost_eq_sum_memberCost]
    exact Finset.sum_eq_single u₀ (fun u hu hne ↦ hzero u hu hne) (fun h ↦ absurd hu₀ h)
  have hsum_sq : ∑ u ∈ T, I.memberCost u P ^ 2 = I.teamCost T P ^ 2 := by
    rw [hcost]
    exact Finset.sum_eq_single u₀
      (fun u hu hne ↦ by rw [hzero u hu hne, zero_pow two_ne_zero])
      (fun h ↦ absurd hu₀ h)
  have hsq : I.workload T P ^ 2 =
      ((Real.sqrt ((T.card : ℝ) - 1) / (T.card : ℝ)) * I.teamCost T P) ^ 2 := by
    rw [I.workload_sq_eq_second_moment_sub_sq_mean hT, hsum_sq, mul_pow, div_pow, div_pow,
      Real.sq_sqrt (by linarith)]
    field_simp [hn_pos.ne']
  have hrhs_nonneg :
      0 ≤ (Real.sqrt ((T.card : ℝ) - 1) / (T.card : ℝ)) * I.teamCost T P :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hn_pos.le) (I.teamCost_nonneg T P)
  exact (sq_eq_sq₀ (I.workload_nonneg T P) hrhs_nonneg).mp hsq

/-! ### Expertise Uneven Distribution (Equation 3) -/

/-- Parallel-axis identity for `expertise` (`main.tex:159`, Equation 3) when `P ⊆ S` is nonempty:
`Expertise(T, P)² = (1 / |P|) ∑_{s ∈ P} reqCost(s, T)² - (Cost(T, P) / |P|)²`. -/
theorem expertise_sq_eq_second_moment_sub_sq_mean (T : Finset Candidate) {P : Finset Skill}
    (hP : P ⊆ I.skills) (hPne : P.Nonempty) :
    I.expertise T P ^ 2 =
      (1 / (P.card : ℝ)) * (∑ s ∈ P, I.reqCost s T ^ 2) -
        (I.teamCost T P / (P.card : ℝ)) ^ 2 := by
  have hinter : I.skills ∩ P = P := Finset.inter_eq_right.mpr hP
  have hn : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_ne_zero
  rw [I.expertise_sq, I.teamCost_eq_sum_reqCost, hinter,
    sum_sq_sub_mean P (fun s ↦ I.reqCost s T) hPne]
  field_simp [hn]

/-- For a nonempty project `P ⊆ S`, `Expertise(T, P) = 0` iff every requirement `s ∈ P` receives
the exact average requirement cost `Cost(T, P) / |P|`. -/
theorem expertise_eq_zero_iff (T : Finset Candidate) {P : Finset Skill}
    (hP : P ⊆ I.skills) (hPne : P.Nonempty) :
    I.expertise T P = 0 ↔ ∀ s ∈ P, I.reqCost s T = I.teamCost T P / (P.card : ℝ) := by
  have hinter : I.skills ∩ P = P := Finset.inter_eq_right.mpr hP
  have hn_pos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hPne.card_pos
  constructor
  · intro he
    have hsq : I.expertise T P ^ 2 = 0 := by rw [he, zero_pow two_ne_zero]
    rw [I.expertise_sq, hinter] at hsq
    have hsum : ∑ s ∈ P, (I.reqCost s T - I.teamCost T P / (P.card : ℝ)) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hsq with hinv | hsum
      · exfalso; exact (one_div_pos.mpr hn_pos).ne' hinv
      · exact hsum
    rw [I.teamCost_eq_sum_reqCost, hinter] at hsum ⊢
    exact (sum_sq_sub_mean_eq_zero_iff P (fun s ↦ I.reqCost s T)).mp hsum
  · intro hall
    have hsq : I.expertise T P ^ 2 = 0 := by
      rw [I.expertise_sq, hinter,
        Finset.sum_eq_zero (fun s hs ↦ by rw [hall s hs, sub_self]; ring), mul_zero]
    exact sq_eq_zero_iff.mp hsq

/-- For a nonempty project `P ⊆ S`, `Expertise(T, P) = 0` iff all project requirements receive
equal total team cost. -/
theorem expertise_eq_zero_iff_pairwise_eq (T : Finset Candidate) {P : Finset Skill}
    (hP : P ⊆ I.skills) (hPne : P.Nonempty) :
    I.expertise T P = 0 ↔ ∀ s ∈ P, ∀ t ∈ P, I.reqCost s T = I.reqCost t T := by
  have hinter : I.skills ∩ P = P := Finset.inter_eq_right.mpr hP
  rw [I.expertise_eq_zero_iff T hP hPne]
  constructor
  · intro h s hs t ht
    rw [h s hs, h t ht]
  · intro h s hs
    have hsum : I.teamCost T P = (P.card : ℝ) * I.reqCost s T := by
      rw [I.teamCost_eq_sum_reqCost, hinter,
        Finset.sum_congr rfl (fun t ht ↦ (h s hs t ht).symm), Finset.sum_const, nsmul_eq_mul]
    have hn : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPne.card_ne_zero
    rw [hsum, mul_div_cancel_left₀ _ hn]

/-- Sharp upper bound for `expertise`: for any nonempty project `P ⊆ S`,
`Expertise(T, P) ≤ (√(|P| - 1) / |P|) * Cost(T, P)`. -/
theorem expertise_le_sqrt_card_sub_one_div_card_mul_teamCost (T : Finset Candidate)
    {P : Finset Skill} (hP : P ⊆ I.skills) (hPne : P.Nonempty) :
    I.expertise T P ≤ (Real.sqrt ((P.card : ℝ) - 1) / (P.card : ℝ)) * I.teamCost T P := by
  have hinter : I.skills ∩ P = P := Finset.inter_eq_right.mpr hP
  have hsq_eq : I.expertise T P =
      Real.sqrt ((1 / (P.card : ℝ)) *
        ∑ s ∈ P, (I.reqCost s T - (∑ t ∈ P, I.reqCost t T) / (P.card : ℝ)) ^ 2) := by
    rw [← Real.sqrt_sq (I.expertise_nonneg T P), I.expertise_sq, I.teamCost_eq_sum_reqCost, hinter]
  rw [hsq_eq, I.teamCost_eq_sum_reqCost, hinter]
  exact sqrt_variance_le_of_nonneg P (fun s ↦ I.reqCost s T) hPne
    (fun s _ ↦ I.reqCost_nonneg s T)

end WorkloadAndExpertise

/-! ### Representation Parity (Equation 4) -/

section RepresentationLaws

variable {Skill : Type u} {Candidate : Type v} (I : CandidatePool Skill Candidate)

/-- Representation Parity always lies in `[0, 1]` (`main.tex:166`, Equation 4). -/
theorem representation_le_one (T : Finset Candidate) : I.representation T ≤ 1 := by
  rw [I.representation_eq_abs_div]
  by_cases hT : T.card = 0
  · simp [hT]
  · have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [div_le_one hn_pos]
    have hadd : ((I.membersWithAttr T .a0).card : ℝ) + ((I.membersWithAttr T .a1).card : ℝ) =
        (T.card : ℝ) := by
      exact_mod_cast I.card_membersWithAttr_add T
    have h0 : (0 : ℝ) ≤ (I.membersWithAttr T .a0).card := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (I.membersWithAttr T .a1).card := Nat.cast_nonneg _
    rw [abs_le]
    exact ⟨by linarith [hadd, h0], by linarith [hadd, h1]⟩

/-- For a nonempty team `T`, `Representation(T, A) = 0` iff the two sensitive attribute classes
have equal cardinality in `T`. -/
theorem representation_eq_zero_iff {T : Finset Candidate} (hT : T.Nonempty) :
    I.representation T = 0 ↔
      (I.membersWithAttr T .a0).card = (I.membersWithAttr T .a1).card := by
  have hn : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_ne_zero
  rw [I.representation_eq_abs_div, div_eq_zero_iff, or_iff_left hn, abs_eq_zero, sub_eq_zero]
  exact Nat.cast_inj

/-- For a nonempty team `T`, `Representation(T, A) = 1` iff `T` is monochromatic (every member
belongs to a single sensitive attribute class). -/
theorem representation_eq_one_iff {T : Finset Candidate} (hT : T.Nonempty) :
    I.representation T = 1 ↔
      I.membersWithAttr T .a0 = ∅ ∨ I.membersWithAttr T .a1 = ∅ := by
  have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hadd : ((I.membersWithAttr T .a0).card : ℝ) + ((I.membersWithAttr T .a1).card : ℝ) =
      (T.card : ℝ) := by
    exact_mod_cast I.card_membersWithAttr_add T
  rw [I.representation_eq_abs_div, div_eq_one_iff_eq hn_pos.ne']
  constructor
  · intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · right
      have h1 : ((I.membersWithAttr T .a1).card : ℝ) = 0 := by linarith
      exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h1)
    · left
      have h0 : ((I.membersWithAttr T .a0).card : ℝ) = 0 := by linarith
      exact Finset.card_eq_zero.mp (Nat.cast_eq_zero.mp h0)
  · rintro (h0 | h1)
    · have h0c : ((I.membersWithAttr T .a0).card : ℝ) = 0 := by simp [h0]
      have h1c : ((I.membersWithAttr T .a1).card : ℝ) = T.card := by linarith
      rw [h0c, h1c, zero_sub, abs_neg, abs_of_pos hn_pos]
    · have h1c : ((I.membersWithAttr T .a1).card : ℝ) = 0 := by simp [h1]
      have h0c : ((I.membersWithAttr T .a0).card : ℝ) = T.card := by linarith
      rw [h0c, h1c, sub_zero, abs_of_pos hn_pos]

/-- Odd-team parity lower bound: if `|T|` is odd, then `Representation(T, A) ≥ 1 / |T|`. -/
theorem inv_card_le_representation_of_odd {T : Finset Candidate} (hodd : Odd T.card) :
    1 / (T.card : ℝ) ≤ I.representation T := by
  have hTne : T.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    exact Finset.card_pos.mp (by omega)
  have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hTne.card_pos
  rw [I.representation_eq_abs_div]
  apply div_le_div_of_nonneg_right _ hn_pos.le
  set a : ℕ := (I.membersWithAttr T .a0).card
  set b : ℕ := (I.membersWithAttr T .a1).card
  have hadd : a + b = T.card := I.card_membersWithAttr_add T
  have hne : a ≠ b := by
    intro heq
    rcases hodd with ⟨k, hk⟩
    omega
  have habs_int : (1 : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
    have hsub : (a : ℤ) - (b : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact Int.one_le_abs hsub
  have habs_real : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast habs_int
  exact habs_real

/-- Any odd-sized team has strictly positive representation disparity. -/
theorem representation_pos_of_odd {T : Finset Candidate} (hodd : Odd T.card) :
    0 < I.representation T := by
  have hTne : T.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    exact Finset.card_pos.mp (by omega)
  have hn_pos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hTne.card_pos
  exact lt_of_lt_of_le (one_div_pos.mpr hn_pos) (I.inv_card_le_representation_of_odd hodd)

/-- Swapping sensitive attributes `A₀ ↔ A₁` leaves `Representation` invariant. -/
theorem representation_flipAttr (T : Finset Candidate) :
    I.flipAttr.representation T = I.representation T := by
  rw [representation_eq_abs_div, representation_eq_abs_div,
    I.membersWithAttr_flipAttr T .a0, I.membersWithAttr_flipAttr T .a1,
    SensitiveAttr.flip_a0, SensitiveAttr.flip_a1, abs_sub_comm]

/-- Scaling skill costs by `c ≥ 0` leaves `Representation` invariant. -/
theorem representation_scaleCost (c : ℝ) (hc : 0 ≤ c) (T : Finset Candidate) :
    (I.scaleCost c hc).representation T = I.representation T := by
  have hmem : ∀ a, (I.scaleCost c hc).membersWithAttr T a = I.membersWithAttr T a := by
    intro a
    ext u
    simp [mem_membersWithAttr_iff]
  rw [representation_eq_abs_div, representation_eq_abs_div, hmem .a0, hmem .a1]

/-- Scaling all skill costs by `c ≥ 0` scales `reqCost` by `c`. -/
theorem reqCost_scaleCost (c : ℝ) (hc : 0 ≤ c) (s : Skill) (T : Finset Candidate) :
    (I.scaleCost c hc).reqCost s T = c * I.reqCost s T := by
  rw [reqCost_eq_sum, reqCost_eq_sum, Finset.mul_sum]
  simp

end RepresentationLaws

/-! ### Cost Difference (Equations 5 & 6), Scaling, and Objective Coupling Trade-Offs -/

section CostDiffAndTradeOffs

variable {Skill : Type u} {Candidate : Type v} [DecidableEq Skill]
  (I : CandidatePool Skill Candidate)

/-- Cost Difference always lies in `[0, 1]` (`main.tex:176`, Equation 6). -/
theorem costDiff_le_one (T : Finset Candidate) (P : Finset Skill) :
    I.costDiff T P ≤ 1 := by
  rw [I.costDiff_eq_abs_div]
  rcases eq_or_lt_of_le (I.teamCost_nonneg T P) with h0 | hpos
  · simp [← h0]
  · rw [div_le_one hpos]
    have hadd := I.teamCost_eq_costAttribute_add T P
    have h0 := I.costAttribute_nonneg T P .a0
    have h1 := I.costAttribute_nonneg T P .a1
    rw [abs_le]
    constructor <;> linarith

/-- When `Cost(T, P) > 0`, `CostDiff(T, A, P) = 0` iff the two sensitive attribute classes
account for equal shares of the team cost. -/
theorem costDiff_eq_zero_iff {T : Finset Candidate} {P : Finset Skill}
    (hcost : 0 < I.teamCost T P) :
    I.costDiff T P = 0 ↔ I.costAttribute T P .a0 = I.costAttribute T P .a1 := by
  rw [I.costDiff_eq_abs_div, div_eq_zero_iff, or_iff_left hcost.ne', abs_eq_zero, sub_eq_zero]

/-- When `Cost(T, P) > 0`, `CostDiff(T, A, P) = 1` iff all project cost falls on a single
sensitive attribute class. -/
theorem costDiff_eq_one_iff {T : Finset Candidate} {P : Finset Skill}
    (hcost : 0 < I.teamCost T P) :
    I.costDiff T P = 1 ↔
      I.costAttribute T P .a0 = 0 ∨ I.costAttribute T P .a1 = 0 := by
  have hadd := I.teamCost_eq_costAttribute_add T P
  have h0 := I.costAttribute_nonneg T P .a0
  have h1 := I.costAttribute_nonneg T P .a1
  rw [I.costDiff_eq_abs_div, div_eq_one_iff_eq hcost.ne']
  constructor
  · intro habs
    rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
    · right; linarith
    · left; linarith
  · rintro (hz | hz)
    · rw [hz, zero_sub, abs_neg, abs_of_nonneg h1]
      linarith
    · rw [hz, sub_zero, abs_of_nonneg h0]
      linarith

/-- Swapping sensitive attributes `A₀ ↔ A₁` leaves `CostDiff` invariant. -/
theorem costDiff_flipAttr (T : Finset Candidate) (P : Finset Skill) :
    I.flipAttr.costDiff T P = I.costDiff T P := by
  have hmc : ∀ u, I.flipAttr.memberCost u P = I.memberCost u P := fun u ↦ by
    rw [memberCost_eq_sum, memberCost_eq_sum]
    simp
  have hca : ∀ a, I.flipAttr.costAttribute T P a = I.costAttribute T P a.flip := fun a ↦ by
    rw [costAttribute_eq_sum_memberCost, costAttribute_eq_sum_memberCost,
      I.membersWithAttr_flipAttr]
    exact Finset.sum_congr rfl fun u _ ↦ hmc u
  have htc : I.flipAttr.teamCost T P = I.teamCost T P := by
    rw [teamCost_eq_sum_memberCost, teamCost_eq_sum_memberCost]
    exact Finset.sum_congr rfl fun u _ ↦ hmc u
  rw [costDiff_eq_abs_div, costDiff_eq_abs_div, hca .a0, hca .a1,
    SensitiveAttr.flip_a0, SensitiveAttr.flip_a1, htc, abs_sub_comm]

/-- Scaling all skill costs by `c ≥ 0` scales `memberCost` by `c`. -/
theorem memberCost_scaleCost (c : ℝ) (hc : 0 ≤ c) (u : Candidate) (P : Finset Skill) :
    (I.scaleCost c hc).memberCost u P = c * I.memberCost u P := by
  rw [memberCost_eq_sum, memberCost_eq_sum, Finset.mul_sum]
  simp

/-- Scaling all skill costs by `c ≥ 0` scales `teamCost` by `c`. -/
theorem teamCost_scaleCost (c : ℝ) (hc : 0 ≤ c) (T : Finset Candidate) (P : Finset Skill) :
    (I.scaleCost c hc).teamCost T P = c * I.teamCost T P := by
  rw [teamCost_eq_sum_memberCost, teamCost_eq_sum_memberCost, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ I.memberCost_scaleCost c hc u P

/-- Scaling all skill costs by `c ≥ 0` scales `workload` by `c`. -/
theorem workload_scaleCost (c : ℝ) (hc : 0 ≤ c) (T : Finset Candidate) (P : Finset Skill) :
    (I.scaleCost c hc).workload T P = c * I.workload T P := by
  have hsq : (I.scaleCost c hc).workload T P ^ 2 = (c * I.workload T P) ^ 2 := by
    rw [workload_sq, mul_pow, workload_sq]
    have hsum :
        ∑ u ∈ T, ((I.scaleCost c hc).memberCost u P -
            (I.scaleCost c hc).teamCost T P / (T.card : ℝ)) ^ 2 =
          c ^ 2 * ∑ u ∈ T, (I.memberCost u P - I.teamCost T P / (T.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [I.memberCost_scaleCost c hc u P, I.teamCost_scaleCost c hc T P]
      ring
    rw [hsum]
    ring
  exact (sq_eq_sq₀ ((I.scaleCost c hc).workload_nonneg T P)
    (mul_nonneg hc (I.workload_nonneg T P))).mp hsq

/-- Scaling all skill costs by `c ≥ 0` scales `expertise` by `c`. -/
theorem expertise_scaleCost (c : ℝ) (hc : 0 ≤ c) (T : Finset Candidate) (P : Finset Skill) :
    (I.scaleCost c hc).expertise T P = c * I.expertise T P := by
  have hsq : (I.scaleCost c hc).expertise T P ^ 2 = (c * I.expertise T P) ^ 2 := by
    rw [expertise_sq, mul_pow, expertise_sq, scaleCost_skills]
    have hsum :
        ∑ s ∈ I.skills ∩ P, ((I.scaleCost c hc).reqCost s T -
            (I.scaleCost c hc).teamCost T P / (P.card : ℝ)) ^ 2 =
          c ^ 2 * ∑ s ∈ I.skills ∩ P, (I.reqCost s T - I.teamCost T P / (P.card : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [I.reqCost_scaleCost c hc s T, I.teamCost_scaleCost c hc T P]
      ring
    rw [hsum]
    ring
  exact (sq_eq_sq₀ ((I.scaleCost c hc).expertise_nonneg T P)
    (mul_nonneg hc (I.expertise_nonneg T P))).mp hsq

/-- Scaling all skill costs by a strictly positive factor `c > 0` leaves `CostDiff` invariant. -/
theorem costDiff_scaleCost {c : ℝ} (hc : 0 < c) (T : Finset Candidate) (P : Finset Skill) :
    (I.scaleCost c hc.le).costDiff T P = I.costDiff T P := by
  have hca : ∀ a, (I.scaleCost c hc.le).costAttribute T P a = c * I.costAttribute T P a := by
    intro a
    have hmem : (I.scaleCost c hc.le).membersWithAttr T a = I.membersWithAttr T a := by
      ext u; simp [mem_membersWithAttr_iff]
    rw [costAttribute_eq_sum_memberCost, costAttribute_eq_sum_memberCost, hmem, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ I.memberCost_scaleCost c hc.le u P
  rw [costDiff_eq_abs_div, costDiff_eq_abs_div, hca .a0, hca .a1,
    I.teamCost_scaleCost c hc.le T P, ← mul_sub, abs_mul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- Fundamental quantitative trade-off between `CostDiff`, `Representation`, `Workload`, and
`Cost`: for every nonempty team `T` with `Cost(T, P) > 0`,
`|CostDiff(T, A, P) - Representation(T, A)| ≤ |T| * Workload(T, P) / Cost(T, P)`. -/
theorem abs_costDiff_sub_representation_le {T : Finset Candidate} {P : Finset Skill}
    (hT : T.Nonempty) (hcost : 0 < I.teamCost T P) :
    |I.costDiff T P - I.representation T| ≤
      ((T.card : ℝ) * I.workload T P) / I.teamCost T P := by
  classical
  set n : ℝ := (T.card : ℝ)
  set C : ℝ := I.teamCost T P
  set μ : ℝ := C / n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hT.card_pos
  have hμ_nonneg : 0 ≤ μ := div_nonneg hcost.le hn_pos.le
  -- Step 1: express the signed discrepancy via attribute signs `σ(u) ∈ {+1, -1}`.
  let σ : Candidate → ℝ := fun u ↦ if I.attr u = .a0 then 1 else -1
  have hσ_abs : ∀ u, |σ u| = 1 := fun u ↦ by
    change |if I.attr u = .a0 then (1 : ℝ) else -1| = 1
    split_ifs <;> norm_num
  have hsum_ca :
      I.costAttribute T P .a0 - I.costAttribute T P .a1 =
        ∑ u ∈ T, σ u * I.memberCost u P := by
    have h0 : ∑ u ∈ I.membersWithAttr T .a0, σ u * I.memberCost u P =
        I.costAttribute T P .a0 := by
      rw [I.costAttribute_eq_sum_memberCost]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have ha := (I.mem_membersWithAttr_iff.mp hu).2
      change (if I.attr u = .a0 then (1 : ℝ) else -1) * I.memberCost u P = _
      simp [ha]
    have h1 : ∑ u ∈ I.membersWithAttr T .a1, σ u * I.memberCost u P =
        -I.costAttribute T P .a1 := by
      rw [I.costAttribute_eq_sum_memberCost, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have ha : I.attr u ≠ .a0 := by
        rw [(I.mem_membersWithAttr_iff.mp hu).2]; decide
      change (if I.attr u = .a0 then (1 : ℝ) else -1) * I.memberCost u P = _
      simp [ha]
    calc
      I.costAttribute T P .a0 - I.costAttribute T P .a1
        = ∑ u ∈ I.membersWithAttr T .a0, σ u * I.memberCost u P +
            ∑ u ∈ I.membersWithAttr T .a1, σ u * I.memberCost u P := by
          rw [h0, h1, sub_eq_add_neg]
      _ = ∑ u ∈ I.membersWithAttr T .a0 ∪ I.membersWithAttr T .a1,
            σ u * I.memberCost u P :=
          (Finset.sum_union (I.disjoint_membersWithAttr T)).symm
      _ = ∑ u ∈ T, σ u * I.memberCost u P := by rw [I.membersWithAttr_union T]
  have hsum_card :
      ((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ) =
        ∑ u ∈ T, σ u := by
    have h0 : ∑ u ∈ I.membersWithAttr T .a0, σ u = ((I.membersWithAttr T .a0).card : ℝ) := by
      have hcongr : ∑ u ∈ I.membersWithAttr T .a0, σ u =
          ∑ _u ∈ I.membersWithAttr T .a0, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have ha := (I.mem_membersWithAttr_iff.mp hu).2
        change (if I.attr u = .a0 then (1 : ℝ) else -1) = 1
        simp [ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ∑ u ∈ I.membersWithAttr T .a1, σ u = -((I.membersWithAttr T .a1).card : ℝ) := by
      have hcongr : ∑ u ∈ I.membersWithAttr T .a1, σ u =
          ∑ _u ∈ I.membersWithAttr T .a1, (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have ha : I.attr u ≠ .a0 := by
          rw [(I.mem_membersWithAttr_iff.mp hu).2]; decide
        change (if I.attr u = .a0 then (1 : ℝ) else -1) = -1
        simp [ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    calc
      ((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)
        = ∑ u ∈ I.membersWithAttr T .a0, σ u + ∑ u ∈ I.membersWithAttr T .a1, σ u := by
          rw [h0, h1, sub_eq_add_neg]
      _ = ∑ u ∈ I.membersWithAttr T .a0 ∪ I.membersWithAttr T .a1, σ u :=
          (Finset.sum_union (I.disjoint_membersWithAttr T)).symm
      _ = ∑ u ∈ T, σ u := by rw [I.membersWithAttr_union T]
  -- Step 2: apply reverse triangle inequality and Cauchy–Schwarz on `∑ |memberCost u P - μ|`.
  have hdiff_eq :
      (I.costAttribute T P .a0 - I.costAttribute T P .a1) -
          μ * (((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)) =
        ∑ u ∈ T, σ u * (I.memberCost u P - μ) := by
    rw [hsum_ca, hsum_card, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    ring
  have htri :
      |(|I.costAttribute T P .a0 - I.costAttribute T P .a1| -
          μ * |((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)|)| ≤
        ∑ u ∈ T, |I.memberCost u P - μ| := by
    have h1 :
        |(|I.costAttribute T P .a0 - I.costAttribute T P .a1| -
            |μ * (((I.membersWithAttr T .a0).card : ℝ) -
              ((I.membersWithAttr T .a1).card : ℝ))|)| ≤
          |(I.costAttribute T P .a0 - I.costAttribute T P .a1) -
            μ * (((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ))| :=
      abs_abs_sub_abs_le_abs_sub _ _
    rw [abs_mul, abs_of_nonneg hμ_nonneg, hdiff_eq] at h1
    refine h1.trans ?_
    calc
      |∑ u ∈ T, σ u * (I.memberCost u P - μ)|
        ≤ ∑ u ∈ T, |σ u * (I.memberCost u P - μ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ u ∈ T, |I.memberCost u P - μ| := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [abs_mul, hσ_abs, one_mul]
  have hcs_sq :
      (∑ u ∈ T, |I.memberCost u P - μ|) ^ 2 ≤ (n * I.workload T P) ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := T) (f := fun u ↦ |I.memberCost u P - μ|)
    have hcongr :
        ∑ u ∈ T, |I.memberCost u P - μ| ^ 2 = ∑ u ∈ T, (I.memberCost u P - μ) ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ sq_abs _
    rw [hcongr] at hsq
    have hwsq : (n * I.workload T P) ^ 2 = n * ∑ u ∈ T, (I.memberCost u P - μ) ^ 2 := by
      rw [mul_pow, I.workload_sq]
      change n ^ 2 * ((1 / n) * ∑ u ∈ T, (I.memberCost u P - μ) ^ 2) = _
      rw [← mul_assoc, mul_one_div, sq, mul_div_cancel_right₀ _ hn_pos.ne']
    exact hsq.trans_eq hwsq.symm
  have hcs : ∑ u ∈ T, |I.memberCost u P - μ| ≤ n * I.workload T P := by
    have hrhs : 0 ≤ n * I.workload T P := mul_nonneg hn_pos.le (I.workload_nonneg T P)
    nlinarith [hcs_sq, hrhs]
  -- Step 3: divide by `C = n * μ > 0`.
  have hcomb :
      |(|I.costAttribute T P .a0 - I.costAttribute T P .a1| -
          μ * |((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)|)| ≤
        n * I.workload T P :=
    htri.trans hcs
  have hdiv :
      |I.costDiff T P - I.representation T| =
        |(|I.costAttribute T P .a0 - I.costAttribute T P .a1| -
          μ * |((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)|)| /
          C := by
    rw [I.costDiff_eq_abs_div, I.representation_eq_abs_div, ← abs_of_pos hcost, ← abs_div]
    congr 1
    change |I.costAttribute T P .a0 - I.costAttribute T P .a1| / C -
        |((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)| / n =
      (|I.costAttribute T P .a0 - I.costAttribute T P .a1| -
        (C / n) * |((I.membersWithAttr T .a0).card : ℝ) - ((I.membersWithAttr T .a1).card : ℝ)|) /
        C
    field_simp [hcost.ne', hn_pos.ne']
  rw [hdiv]
  exact div_le_div_of_nonneg_right hcomb hcost.le

/-- When a nonempty team with positive cost achieves perfectly even workload (`Workload = 0`),
its Cost Difference equals its Representation Parity identically. -/
theorem costDiff_eq_representation_of_workload_eq_zero {T : Finset Candidate} {P : Finset Skill}
    (hT : T.Nonempty) (hcost : 0 < I.teamCost T P) (hw : I.workload T P = 0) :
    I.costDiff T P = I.representation T := by
  have h := I.abs_costDiff_sub_representation_le hT hcost
  rw [hw, mul_zero, zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Quantitative odd-team fairness trade-off: for any team of odd size with positive cost,
`1 / |T| ≤ CostDiff(T, A, P) + |T| * Workload(T, P) / Cost(T, P)`. -/
theorem odd_team_fairness_tradeoff {T : Finset Candidate} {P : Finset Skill}
    (hodd : Odd T.card) (hcost : 0 < I.teamCost T P) :
    1 / (T.card : ℝ) ≤
      I.costDiff T P + ((T.card : ℝ) * I.workload T P) / I.teamCost T P := by
  have hT : T.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    exact Finset.card_pos.mp (by omega)
  have hrep := I.inv_card_le_representation_of_odd hodd
  have hcoup := I.abs_costDiff_sub_representation_le hT hcost
  have hsub : I.representation T - I.costDiff T P ≤
      ((T.card : ℝ) * I.workload T P) / I.teamCost T P := by
    have := neg_le_abs (I.costDiff T P - I.representation T)
    linarith
  linarith

/-- Odd-team fairness impossibility: a team of odd cardinality with positive project cost cannot
simultaneously achieve zero workload unevenness and zero cost difference. -/
theorem not_workload_zero_and_costDiff_zero_of_odd {T : Finset Candidate} {P : Finset Skill}
    (hodd : Odd T.card) (hcost : 0 < I.teamCost T P) :
    ¬ (I.workload T P = 0 ∧ I.costDiff T P = 0) := by
  rintro ⟨hw, hcd⟩
  have hT : T.Nonempty := by
    rcases hodd with ⟨k, hk⟩
    exact Finset.card_pos.mp (by omega)
  have htrade := I.odd_team_fairness_tradeoff hodd hcost
  rw [hw, hcd, mul_zero, zero_div, add_zero] at htrade
  have hpos : (0 : ℝ) < 1 / (T.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hT.card_pos)
  linarith

/-- If a nonempty team with positive cost is monochromatic (`Representation = 1`), then its
`CostDiff` is necessarily `1` as well. -/
theorem costDiff_eq_one_of_representation_eq_one {T : Finset Candidate} {P : Finset Skill}
    (hT : T.Nonempty) (hcost : 0 < I.teamCost T P) (hrep : I.representation T = 1) :
    I.costDiff T P = 1 := by
  rw [I.costDiff_eq_one_iff hcost]
  rcases (I.representation_eq_one_iff hT).mp hrep with h0 | h1
  · left; rw [I.costAttribute_eq_sum_memberCost, h0, Finset.sum_empty]
  · right; rw [I.costAttribute_eq_sum_memberCost, h1, Finset.sum_empty]

/-! ### Section 5 Freelancer Uniform-Cost Specialization (`main.tex:253-256`) -/

/-- In the Section 5 Freelancer uniform-cost model (`main.tex:253-256`), a candidate's project cost
equals the number of their skills matching `S ∩ P` multiplied by their base cost. -/
theorem memberCost_ofUniformSkillCost
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr)
    (u : Candidate) (P : Finset Skill) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).memberCost u P =
      (((skills ∩ P) ∩ skillSet u).card : ℝ) * baseCost u := by
  rw [memberCost_eq_sum, ofUniformSkillCost_skills]
  simp only [ofUniformSkillCost_cost]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (skills ∩ P).filter (fun s ↦ s ∈ skillSet u) = (skills ∩ P) ∩ skillSet u := by
    ext s
    simp [Finset.mem_filter, Finset.mem_inter, and_assoc]
  rw [hfilt]

/-- In the Section 5 Freelancer uniform-cost model (`main.tex:253-256`), the total team cost is
the sum over `u ∈ T` of `|(S ∩ P) ∩ skillSet(u)| * baseCost(u)`. -/
theorem teamCost_ofUniformSkillCost
    (skills : Finset Skill) (pool : Finset Candidate)
    (skillSet : Candidate → Finset Skill) (baseCost : Candidate → ℝ)
    (baseCost_nonneg : ∀ u, 0 ≤ baseCost u) (attr : Candidate → SensitiveAttr)
    (T : Finset Candidate) (P : Finset Skill) :
    (ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr).teamCost T P =
      ∑ u ∈ T, (((skills ∩ P) ∩ skillSet u).card : ℝ) * baseCost u := by
  rw [teamCost_eq_sum_memberCost]
  exact Finset.sum_congr rfl fun u _ ↦
    memberCost_ofUniformSkillCost skills pool skillSet baseCost baseCost_nonneg attr u P

end CostDiffAndTradeOffs

end CandidatePool

end Papers.arxiv_2306_07023
