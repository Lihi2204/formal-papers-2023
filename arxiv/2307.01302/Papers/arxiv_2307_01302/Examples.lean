module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, Marek Szykuła, "Primitive
   Automata that are Synchronizing", arXiv:2307.01302, https://arxiv.org/abs/2307.01302.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2307_01302.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FinCases
import Papers.arxiv_2307_01302.KnownCases
import Papers.arxiv_2307_01302.Semiconstant

/-! # Examples and Non-Vacuity Witnesses

Formalization of Examples 1 and 2 (`fig:NonprimitiveSynchro`, `ex:PrimitiveNonSynchro`,
`fig:PrimitiveNonSynchro`) and the surrounding remarks (lines 343–345) from
*Primitive Automata that are Synchronizing* by Igor Rystsov and Marek Szykuła
(`arXiv:2307.01302`), together with non-degenerate intended-domain joint-hypothesis
witnesses for the main theorems.

## Main definitions

- `example1Left`, `example1Right`: the two non-primitive synchronizing automata from
  Figure 1 (`fig:NonprimitiveSynchro`, Example 1, lines 177–225).
- `example2Left`, `example2Right`: the two primitive non-synchronizing automata from
  Figure 2 (`fig:PrimitiveNonSynchro`, Example 2, `ex:PrimitiveNonSynchro`, lines 261–326).
- `witnessPrimitivePSc`, `witnessPrimitivePU`, `witnessPrimitiveAperiodic`,
  `witnessPrimeCycle`: non-degenerate concrete witnesses jointly inhabiting the main
  theorems of Sections 3.1, 4.2, and 4.3.

## Main results

- `example1_combined`: both automata in Figure 1 are strongly connected, non-primitive,
  and synchronizing with only permutational / deficiency-1 letters; the right automaton
  is almost-group; and letter `a` of both satisfies Strong Conjecture condition (3).
- `example2_combined`: both automata in Figure 2 are primitive and non-synchronizing
  with letter `a` of deficiency 2 failing Strong Conjecture condition (3) and the
  remaining letters permutational.
- `witnessPrimitivePSc_joint`, `witnessPrimitivePU_joint`,
  `witnessPrimitiveAperiodic_joint`, `witnessPrimeCycle_joint`: intended-domain
  joint-hypothesis non-vacuity theorems.
-/

public section

namespace Papers.arxiv_2307_01302

open Cslib

/-! ### Helper Utilities for Concrete Finite Automata -/

section Helpers

private lemma rank_eq_card_image {n : ℕ} (f : Fin n → Fin n) :
    rank f = (Finset.univ.image f).card := by
  rw [rank_eq_ncard_range, Set.ncard_eq_toFinset_card']
  congr 1
  ext y
  simp

private lemma letter_deficiency_eq {n m : ℕ} (A : FLTS (Fin n) (Fin m)) (a : Fin m) :
    deficiency (letterMap A a) = n - (Finset.univ.image fun q ↦ A.tr q a).card := by
  have hEq : (fun q ↦ letterMap A a q) = fun q ↦ A.tr q a := funext (letterMap_apply A a)
  have h1 := rank_add_deficiency (fun q ↦ A.tr q a)
  have h2 := rank_eq_card_image (fun q ↦ A.tr q a)
  have hdef : deficiency (letterMap A a) = deficiency (fun q ↦ A.tr q a) :=
    congrArg deficiency hEq
  rw [hdef]
  rw [Fintype.card_fin] at h1
  omega

private lemma letter_isPermutational_iff_def_zero {n m : ℕ} (A : FLTS (Fin n) (Fin m)) (a : Fin m) :
    IsPermutational (letterMap A a) ↔ deficiency (letterMap A a) = 0 :=
  (deficiency_eq_zero_iff_isPermutational (fun q ↦ letterMap A a q)).symm

private lemma isResetWord_of_mtr {Q α : Type*} (A : FLTS Q α) (w : List α) (q₀ : Q)
    (h : ∀ x : Q, A.mtr x w = q₀) : IsResetWord A w := by
  rw [isResetWord_iff]
  refine (rank_eq_one_iff (fun x ↦ wordMap A w x)).mpr ⟨q₀, fun x ↦ ?_⟩
  rw [wordMap_apply]
  exact h x

private lemma not_isSynchronizing_of_invariant_pairs {Q α : Type*} {A : FLTS Q α}
    (U : Q → Q → Prop) (hU_ne : ∀ s t : Q, U s t → s ≠ t)
    (hU_nonempty : ∃ s t : Q, U s t)
    (hU_inv : ∀ a : α, ∀ s t : Q, U s t → U (A.tr s a) (A.tr t a)) :
    ¬ IsSynchronizing A := by
  intro hsync
  rcases hU_nonempty with ⟨s₀, t₀, hst₀⟩
  rcases (isSynchronizing_iff_exists_resetWord A).mp hsync with ⟨w, hw⟩
  rcases (rank_eq_one_iff (fun x ↦ wordMap A w x)).mp ((isResetWord_iff A w).mp hw) with ⟨q₀, hq₀⟩
  have hinv_word : ∀ w : List α, ∀ s t : Q, U s t → U (A.mtr s w) (A.mtr t w) := by
    intro w
    induction w with
    | nil => intro s t hst; exact hst
    | cons a u ih =>
      intro s t hst
      exact ih (A.tr s a) (A.tr t a) (hU_inv a s t hst)
  have hUfinal := hinv_word w s₀ t₀ hst₀
  rw [← wordMap_apply, ← wordMap_apply, hq₀ s₀, hq₀ t₀] at hUfinal
  exact hU_ne q₀ q₀ hUfinal rfl

private lemma isPrimitive_of_nontrivial_imp_all_rel {Q α : Type*} {A : FLTS Q α}
    (p₀ : Q)
    (h : ∀ ρ : Q → Q → Prop, Equivalence ρ → IsInvariant (transitionMonoid A) ρ →
      (∃ s t : Q, s ≠ t ∧ ρ s t) → ∀ x : Q, ρ p₀ x) :
    IsPrimitive A := by
  rw [isPrimitive_iff, isPrimitiveMonoid_iff]
  intro ρ hρ
  rcases (isCongruence_iff _ ρ).mp hρ with ⟨heqv, hinv⟩
  rw [isTrivialRel_iff]
  by_cases hEq : ρ = Eq
  · exact Or.inl hEq
  · right
    have hex : ∃ s t : Q, s ≠ t ∧ ρ s t := by
      by_contra hall
      push Not at hall
      apply hEq
      funext s t
      apply propext
      exact ⟨fun hst ↦ by_contra fun hne ↦ hall s t hne hst, fun h ↦ h ▸ heqv.refl s⟩
    have hall := h ρ heqv hinv hex
    funext x y
    apply propext
    exact ⟨fun _ ↦ trivial, fun _ ↦ heqv.trans (heqv.symm (hall x)) (hall y)⟩

private lemma isPrimitive_of_pair_reach {Q α : Type*} {A : FLTS Q α}
    (p₀ q₀ : Q)
    (hreach_all : ∀ s t : Q, s ≠ t →
      ∃ w : List α, (A.mtr s w = p₀ ∧ A.mtr t w = q₀) ∨
        (A.mtr s w = q₀ ∧ A.mtr t w = p₀))
    (hspread : ∀ x : Q, x ≠ p₀ → ∃ w : List α,
      (A.mtr p₀ w = p₀ ∧ A.mtr q₀ w = x) ∨
      (A.mtr q₀ w = p₀ ∧ A.mtr p₀ w = x)) :
    IsPrimitive A := by
  refine isPrimitive_of_nontrivial_imp_all_rel p₀ fun ρ heqv hinv ⟨s, t, hne, hst⟩ x ↦ ?_
  obtain ⟨w₁, hw₁⟩ := hreach_all s t hne
  have hrel_pq : ρ p₀ q₀ := by
    have h1 := hinv.apply (wordMap_mem_transitionMonoid A w₁) hst
    rw [wordMap_apply, wordMap_apply] at h1
    rcases hw₁ with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rwa [hs, ht] at h1
    · rw [hs, ht] at h1; exact heqv.symm h1
  by_cases hx : x = p₀
  · exact hx ▸ heqv.refl p₀
  · obtain ⟨w₂, hw₂⟩ := hspread x hx
    have h2 := hinv.apply (wordMap_mem_transitionMonoid A w₂) hrel_pq
    rw [wordMap_apply, wordMap_apply] at h2
    rcases hw₂ with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · rwa [hp, hq] at h2
    · rw [hp, hq] at h2; exact heqv.symm h2

end Helpers

/-! ### Example 1 (`fig:NonprimitiveSynchro`, lines 177–225) -/

section Example1

/-- Left automaton of Figure 1 (`fig:NonprimitiveSynchro`): 3 states `q₀, q₁, q₂`,
letters `a = 0` (`q₀↔q₁, q₂↦q₁`) and `b = 1` (`q₀↦q₂, q₁↔q₂`). -/
def example1Left : FLTS (Fin 3) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 2
    | 1, 1 => 2
    | 1, 2 => 1

/-- Right automaton of Figure 1 (`fig:NonprimitiveSynchro`): 5 states `q₀, …, q₄`,
letters `a = 0` (`q₁↦q₂↦q₃↦q₀↔q₄`) and `b = 1` (`(q₀ q₁ q₂)(q₃ q₄)`). -/
def example1Right : FLTS (Fin 5) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 4
    | 0, 1 => 2
    | 0, 2 => 3
    | 0, 3 => 0
    | 0, 4 => 0
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 0
    | 1, 3 => 4
    | 1, 4 => 3

theorem example1Left_isResetWord_ab : IsResetWord example1Left [0, 1] :=
  isResetWord_of_mtr example1Left [0, 1] 2 fun x ↦ by fin_cases x <;> rfl

theorem example1Left_synchronizing : IsSynchronizing example1Left :=
  (isSynchronizing_iff_exists_resetWord example1Left).mpr ⟨[0, 1], example1Left_isResetWord_ab⟩

theorem example1Left_stronglyConnected : IsStronglyConnected example1Left := by
  rw [isStronglyConnected_iff, isTransitive_iff]
  intro s t
  have hex : ∀ s t : Fin 3, ∃ w : List (Fin 2), example1Left.mtr s w = t := by
    intro s t
    fin_cases s <;> fin_cases t
    · exact ⟨[], rfl⟩
    · exact ⟨[0], rfl⟩
    · exact ⟨[1], rfl⟩
    · exact ⟨[0], rfl⟩
    · exact ⟨[], rfl⟩
    · exact ⟨[1], rfl⟩
    · exact ⟨[0, 0], rfl⟩
    · exact ⟨[0], rfl⟩
    · exact ⟨[], rfl⟩
  obtain ⟨w, hw⟩ := hex s t
  exact ⟨wordMap example1Left w, wordMap_mem_transitionMonoid example1Left w,
    (wordMap_apply _ _ _).trans hw⟩

theorem example1Left_not_primitive : ¬ IsPrimitive example1Left := by
  intro hprim
  let ρ : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 2 ↔ y = 2)
  have hcong : IsCongruence (transitionMonoid example1Left) ρ := by
    rw [isCongruence_iff]
    refine ⟨⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩, ?_⟩
    rw [isInvariant_transitionMonoid_iff]
    intro a s t hst
    fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [ρ, example1Left] at hst ⊢
  have htriv := (isPrimitiveMonoid_iff _).mp ((isPrimitive_iff _).mp hprim) ρ hcong
  rcases (isTrivialRel_iff ρ).mp htriv with hEq | hTop
  · have h01 : ρ 0 1 := by simp [ρ]
    rw [hEq] at h01
    exact absurd h01 (by decide)
  · have h02 : ρ 0 2 := by rw [hTop]; trivial
    simp [ρ] at h02

theorem example1Left_deficiency :
    deficiency (letterMap example1Left 0) = 1 ∧ deficiency (letterMap example1Left 1) = 1 := by
  constructor
  · rw [letter_deficiency_eq]; decide
  · rw [letter_deficiency_eq]; decide

theorem example1Left_strongCond3_a : SatisfiesStrongCond3 (letterMap example1Left 0) := by
  have hEq : (fun q ↦ letterMap example1Left 0 q) = fun q ↦ example1Left.tr q 0 :=
    funext (letterMap_apply example1Left 0)
  change SatisfiesStrongCond3 (fun q ↦ letterMap example1Left 0 q)
  rw [hEq, satisfiesStrongCond3_iff]
  let f : Fin 3 → Fin 3 := fun q ↦ example1Left.tr q 0
  let s := Relation.EqvGen.setoid (funcRel f)
  have h01 : Quotient.mk s 0 = Quotient.mk s 1 :=
    Quotient.sound (Relation.EqvGen.rel 0 1 ((funcRel_iff f 0 1).mpr rfl))
  have h21 : Quotient.mk s 2 = Quotient.mk s 1 :=
    Quotient.sound (Relation.EqvGen.rel 2 1 ((funcRel_iff f 2 1).mpr rfl))
  refine ⟨Quotient.mk s 1, ?_, ?_⟩
  · have hsub : {q : Fin 3 | Quotient.mk s q = Quotient.mk s 1 ∧
        q ∈ Function.periodicPts f} ⊆ {0, 1} := by
      have h01_closed : ∀ m : ℕ, 0 < m → ∀ x : Fin 3, f^[m] x = 0 ∨ f^[m] x = 1 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          intro x
          fin_cases x <;> decide
        | succ m _ ih =>
          intro x
          rw [Function.iterate_succ_apply']
          rcases ih x with h0 | h1
          · right; rw [h0]; rfl
          · left; rw [h1]; rfl
      rintro q ⟨_, hper⟩
      rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hfn⟩
      have hq01 := h01_closed n hn q
      rw [hfn] at hq01
      rcases hq01 with rfl | rfl
      · exact Set.mem_insert 0 {1}
      · exact Set.mem_insert_of_mem 0 rfl
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le 0 {1}).trans (by simp))
  · intro q hq
    exfalso
    fin_cases q
    · exact hq h01
    · exact hq rfl
    · exact hq h21

theorem example1Right_isResetWord_a2ba3 : IsResetWord example1Right [0, 0, 1, 0, 0, 0] :=
  isResetWord_of_mtr example1Right [0, 0, 1, 0, 0, 0] 0 fun x ↦ by fin_cases x <;> rfl

theorem example1Right_synchronizing : IsSynchronizing example1Right :=
  (isSynchronizing_iff_exists_resetWord example1Right).mpr
    ⟨[0, 0, 1, 0, 0, 0], example1Right_isResetWord_a2ba3⟩

theorem example1Right_stronglyConnected : IsStronglyConnected example1Right := by
  rw [isStronglyConnected_iff, isTransitive_iff]
  intro s t
  have hto0 : ∀ x : Fin 5, ∃ w : List (Fin 2), example1Right.mtr x w = 0 := by
    intro x
    fin_cases x
    · exact ⟨[], rfl⟩
    · exact ⟨[0, 0, 0], rfl⟩
    · exact ⟨[0, 0], rfl⟩
    · exact ⟨[0], rfl⟩
    · exact ⟨[0], rfl⟩
  have hfrom0 : ∀ y : Fin 5, ∃ w : List (Fin 2), example1Right.mtr 0 w = y := by
    intro y
    fin_cases y
    · exact ⟨[], rfl⟩
    · exact ⟨[1], rfl⟩
    · exact ⟨[1, 0], rfl⟩
    · exact ⟨[1, 0, 0], rfl⟩
    · exact ⟨[0], rfl⟩
  obtain ⟨w₁, hw₁⟩ := hto0 s
  obtain ⟨w₂, hw₂⟩ := hfrom0 t
  refine ⟨wordMap example1Right (w₁ ++ w₂), wordMap_mem_transitionMonoid _ _, ?_⟩
  rw [wordMap_apply, FLTS.mtr_append_eq, hw₁, hw₂]

theorem example1Right_not_primitive : ¬ IsPrimitive example1Right := by
  intro hprim
  let ρ : Fin 5 → Fin 5 → Prop := fun x y ↦ x = y ∨ (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3)
  have hcong : IsCongruence (transitionMonoid example1Right) ρ := by
    rw [isCongruence_iff]
    refine ⟨⟨fun _ ↦ Or.inl rfl, ?_, ?_⟩, ?_⟩
    · intro x y hxy; fin_cases x <;> fin_cases y <;> simp [ρ] at hxy ⊢
    · intro x y z hxy hyz; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [ρ] at hxy hyz ⊢
    · rw [isInvariant_transitionMonoid_iff]
      intro a s t hst
      fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [ρ, example1Right] at hst ⊢
  have htriv := (isPrimitiveMonoid_iff _).mp ((isPrimitive_iff _).mp hprim) ρ hcong
  rcases (isTrivialRel_iff ρ).mp htriv with hEq | hTop
  · have h34 : ρ 3 4 := by simp [ρ]
    rw [hEq] at h34
    exact absurd h34 (by decide)
  · have h03 : ρ 0 3 := by rw [hTop]; trivial
    simp [ρ] at h03

theorem example1Right_isAlmostGroup : IsAlmostGroup example1Right := by
  have hdef_a : deficiency (letterMap example1Right 0) = 1 := by
    rw [letter_deficiency_eq]; decide
  have hperm_b : IsPermutational (letterMap example1Right 1) := by
    rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
  have hnotperm_a : ¬ IsPermutational (letterMap example1Right 0) := by
    rw [letter_isPermutational_iff_def_zero, hdef_a]; decide
  rw [isAlmostGroup_iff]
  refine ⟨⟨0, hnotperm_a, fun a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
  · fin_cases a
    · rfl
    · exact absurd hperm_b ha
  · fin_cases a
    · exact hdef_a
    · exact absurd hperm_b ha

theorem example1Right_strongCond3_a : SatisfiesStrongCond3 (letterMap example1Right 0) := by
  have hEq : (fun q ↦ letterMap example1Right 0 q) = fun q ↦ example1Right.tr q 0 :=
    funext (letterMap_apply example1Right 0)
  change SatisfiesStrongCond3 (fun q ↦ letterMap example1Right 0 q)
  rw [hEq, satisfiesStrongCond3_iff]
  let f : Fin 5 → Fin 5 := fun q ↦ example1Right.tr q 0
  let s := Relation.EqvGen.setoid (funcRel f)
  have h12 : Quotient.mk s 1 = Quotient.mk s 2 :=
    Quotient.sound (Relation.EqvGen.rel 1 2 ((funcRel_iff f 1 2).mpr rfl))
  have h23 : Quotient.mk s 2 = Quotient.mk s 3 :=
    Quotient.sound (Relation.EqvGen.rel 2 3 ((funcRel_iff f 2 3).mpr rfl))
  have h30 : Quotient.mk s 3 = Quotient.mk s 0 :=
    Quotient.sound (Relation.EqvGen.rel 3 0 ((funcRel_iff f 3 0).mpr rfl))
  have h40 : Quotient.mk s 4 = Quotient.mk s 0 :=
    Quotient.sound (Relation.EqvGen.rel 4 0 ((funcRel_iff f 4 0).mpr rfl))
  refine ⟨Quotient.mk s 0, ?_, ?_⟩
  · have hsub : {q : Fin 5 | Quotient.mk s q = Quotient.mk s 0 ∧
        q ∈ Function.periodicPts f} ⊆ {0, 4} := by
      have h04_closed : ∀ m : ℕ, 3 ≤ m → ∀ x : Fin 5, f^[m] x = 0 ∨ f^[m] x = 4 := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          intro x
          fin_cases x <;> decide
        | succ m _ ih =>
          intro x
          rw [Function.iterate_succ_apply']
          rcases ih x with h0 | h4
          · right; rw [h0]; rfl
          · left; rw [h4]; rfl
      rintro q ⟨_, hper⟩
      rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hfn⟩
      have hiter_mul : ∀ k : ℕ, f^[k * n] q = q := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfn]
      have h3n := h04_closed (3 * n) (by omega) q
      rw [hiter_mul 3] at h3n
      rcases h3n with rfl | rfl
      · exact Set.mem_insert 0 {4}
      · exact Set.mem_insert_of_mem 0 rfl
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_insert_le 0 {4}).trans (by simp))
  · intro q hq
    exfalso
    fin_cases q
    · exact hq rfl
    · exact hq (h12.trans (h23.trans h30))
    · exact hq (h23.trans h30)
    · exact hq h30
    · exact hq h40

/-- Combined statement of Example 1 (lines 218–225) and remark (line 343). -/
theorem example1_combined :
    (IsStronglyConnected example1Left ∧ ¬ IsPrimitive example1Left ∧
      IsSynchronizing example1Left ∧
      (∀ a : Fin 2, IsPermutational (letterMap example1Left a) ∨
        deficiency (letterMap example1Left a) = 1) ∧
      SatisfiesStrongCond3 (letterMap example1Left 0)) ∧
    (IsStronglyConnected example1Right ∧ ¬ IsPrimitive example1Right ∧
      IsSynchronizing example1Right ∧ IsAlmostGroup example1Right ∧
      SatisfiesStrongCond3 (letterMap example1Right 0)) := by
  refine ⟨⟨example1Left_stronglyConnected, example1Left_not_primitive,
    example1Left_synchronizing, ?_, example1Left_strongCond3_a⟩,
    ⟨example1Right_stronglyConnected, example1Right_not_primitive,
    example1Right_synchronizing, example1Right_isAlmostGroup, example1Right_strongCond3_a⟩⟩
  intro a
  fin_cases a
  · exact Or.inr example1Left_deficiency.1
  · exact Or.inr example1Left_deficiency.2

end Example1

/-! ### Example 2 (`ex:PrimitiveNonSynchro`, `fig:PrimitiveNonSynchro`, lines 261–326) -/

section Example2

/-- Left automaton of Figure 2 (`fig:PrimitiveNonSynchro`): 5 states `q₀, …, q₄`,
letter `a = 0` (`q₀↔q₁, q₄↦q₀, q₂↦q₃, q₃↦q₃`, deficiency `2`) and
permutational letter `b = 1` (`(q₀)(q₁ q₂ q₃ q₄)`). -/
def example2Left : FLTS (Fin 5) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 3
    | 0, 3 => 3
    | 0, 4 => 0
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 3
    | 1, 3 => 4
    | 1, 4 => 1

/-- Right automaton of Figure 2 (`fig:PrimitiveNonSynchro`): 5 states `q₀, …, q₄`,
letter `a = 0` (`q₀↦q₃↦q₄↦q₀, q₂↦q₃, q₁↦q₀`, deficiency `2`),
permutational letters `b = 1` (`(q₁ q₄)(q₀ q₂)(q₃)`) and `c = 2` (`(q₁ q₂)`). -/
def example2Right : FLTS (Fin 5) (Fin 3) where
  tr q a := match a, q with
    | 0, 0 => 3
    | 0, 1 => 0
    | 0, 2 => 3
    | 0, 3 => 4
    | 0, 4 => 0
    | 1, 0 => 2
    | 1, 1 => 4
    | 1, 2 => 0
    | 1, 3 => 3
    | 1, 4 => 1
    | 2, 0 => 0
    | 2, 1 => 2
    | 2, 2 => 1
    | 2, 3 => 3
    | 2, 4 => 4

theorem example2Left_letters :
    deficiency (letterMap example2Left 0) = 2 ∧ IsPermutational (letterMap example2Left 1) := by
  constructor
  · rw [letter_deficiency_eq]; decide
  · rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide

theorem example2Left_primitive : IsPrimitive example2Left := by
  apply isPrimitive_of_pair_reach (p₀ := 0) (q₀ := 1)
  · intro s t hne
    fin_cases s <;> fin_cases t
    · exact absurd rfl hne
    · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[], Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[1, 1, 1, 0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1, 1, 0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[0, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  · intro x hx
    fin_cases x
    · exact absurd rfl hx
    · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 1, 1], Or.inl ⟨rfl, rfl⟩⟩

theorem example2Left_not_synchronizing : ¬ IsSynchronizing example2Left := by
  let U : Fin 5 → Fin 5 → Prop := fun x y ↦
    (x = 0 ∧ y ≠ 0) ∨ (y = 0 ∧ x ≠ 0) ∨
    (x = 1 ∧ y = 3) ∨ (x = 3 ∧ y = 1) ∨
    (x = 2 ∧ y = 4) ∨ (x = 4 ∧ y = 2)
  apply not_isSynchronizing_of_invariant_pairs U
  · intro s t hst; fin_cases s <;> fin_cases t <;> simp [U] at hst ⊢
  · exact ⟨0, 1, by simp [U]⟩
  · intro a s t hst
    fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [U, example2Left] at hst ⊢

theorem example2Left_not_strongCond3_a : ¬ SatisfiesStrongCond3 (letterMap example2Left 0) := by
  have hEq : (fun q ↦ letterMap example2Left 0 q) = fun q ↦ example2Left.tr q 0 :=
    funext (letterMap_apply example2Left 0)
  change ¬ SatisfiesStrongCond3 (fun q ↦ letterMap example2Left 0 q)
  rw [hEq, satisfiesStrongCond3_iff]
  rintro ⟨c₀, _, hother⟩
  let f : Fin 5 → Fin 5 := fun q ↦ example2Left.tr q 0
  let s := Relation.EqvGen.setoid (funcRel f)
  have hcomp_sep : ∀ x y : Fin 5, Relation.EqvGen (funcRel f) x y →
      ((x = 2 ∨ x = 3) ↔ (y = 2 ∨ y = 3)) := by
    intro x y hxy
    induction hxy with
    | rel a b hab =>
      have hfab : f a = b := (funcRel_iff f a b).mp hab
      fin_cases a <;> fin_cases b <;> simp [f, example2Left] at hfab ⊢
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h42_ne : Quotient.mk s 4 ≠ Quotient.mk s 2 := by
    intro heq
    have hsep := hcomp_sep 4 2 (Quotient.exact heq)
    simp at hsep
  have hnotper_4 : (4 : Fin 5) ∉ Function.periodicPts f := by
    intro hper
    rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hfn⟩
    have hne4 : ∀ m : ℕ, 0 < m → f^[m] 4 = 0 ∨ f^[m] 4 = 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => left; rfl
      | succ m _ ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h0 | h1
        · right; rw [h0]; rfl
        · left; rw [h1]; rfl
    rcases hne4 n hn with h | h <;> rw [hfn] at h <;> exact absurd h (by decide)
  have hnotper_2 : (2 : Fin 5) ∉ Function.periodicPts f := by
    intro hper
    rcases Function.mem_periodicPts.mp hper with ⟨n, hn, hfn⟩
    have h3 : ∀ m : ℕ, 0 < m → f^[m] 2 = 3 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [Function.iterate_succ_apply', ih]; rfl
    have := h3 n hn
    rw [hfn] at this
    exact absurd this (by decide)
  by_cases hc : Quotient.mk s 4 = c₀
  · exact hnotper_2 (hother 2 (hc ▸ h42_ne.symm))
  · exact hnotper_4 (hother 4 hc)

theorem example2Right_letters :
    deficiency (letterMap example2Right 0) = 2 ∧
    IsPermutational (letterMap example2Right 1) ∧
    IsPermutational (letterMap example2Right 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [letter_deficiency_eq]; decide
  · rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
  · rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide

theorem example2Right_primitive : IsPrimitive example2Right := by
  apply isPrimitive_of_pair_reach (p₀ := 3) (q₀ := 0)
  · intro s t hne
    fin_cases s <;> fin_cases t
    · exact absurd rfl hne
    · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 0], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 0], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 0], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[1], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact ⟨[1, 2, 1], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[2, 0], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 2, 1], Or.inr ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
  · intro x hx
    fin_cases x
    · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1, 2], Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
    · exact absurd rfl hx
    · exact ⟨[1, 2, 1], Or.inl ⟨rfl, rfl⟩⟩

theorem example2Right_not_synchronizing : ¬ IsSynchronizing example2Right := by
  let U : Fin 5 → Fin 5 → Prop := fun x y ↦
    (x = 3 ∧ y ≠ 3) ∨ (y = 3 ∧ x ≠ 3) ∨
    (x = 0 ∧ y = 4) ∨ (x = 4 ∧ y = 0) ∨
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
  apply not_isSynchronizing_of_invariant_pairs U
  · intro s t hst; fin_cases s <;> fin_cases t <;> simp [U] at hst ⊢
  · exact ⟨3, 0, by simp [U]⟩
  · intro a s t hst
    fin_cases a <;> fin_cases s <;> fin_cases t <;> simp [U, example2Right] at hst ⊢

theorem example2Right_not_strongCond3_a : ¬ SatisfiesStrongCond3 (letterMap example2Right 0) := by
  have hEq : (fun q ↦ letterMap example2Right 0 q) = fun q ↦ example2Right.tr q 0 :=
    funext (letterMap_apply example2Right 0)
  change ¬ SatisfiesStrongCond3 (fun q ↦ letterMap example2Right 0 q)
  rw [hEq, satisfiesStrongCond3_iff]
  rintro ⟨c₀, hcard, _⟩
  let f : Fin 5 → Fin 5 := fun q ↦ example2Right.tr q 0
  let s := Relation.EqvGen.setoid (funcRel f)
  have h03 : Quotient.mk s 0 = Quotient.mk s 3 :=
    Quotient.sound (Relation.EqvGen.rel 0 3 ((funcRel_iff f 0 3).mpr rfl))
  have h34 : Quotient.mk s 3 = Quotient.mk s 4 :=
    Quotient.sound (Relation.EqvGen.rel 3 4 ((funcRel_iff f 3 4).mpr rfl))
  have h10 : Quotient.mk s 1 = Quotient.mk s 0 :=
    Quotient.sound (Relation.EqvGen.rel 1 0 ((funcRel_iff f 1 0).mpr rfl))
  have h23 : Quotient.mk s 2 = Quotient.mk s 3 :=
    Quotient.sound (Relation.EqvGen.rel 2 3 ((funcRel_iff f 2 3).mpr rfl))
  have hall_eq : ∀ q : Fin 5, Quotient.mk s q = Quotient.mk s 0 := by
    intro q
    fin_cases q
    · rfl
    · exact h10
    · exact h23.trans h03.symm
    · exact h03.symm
    · exact h34.symm.trans h03.symm
  have hc₀ : c₀ = Quotient.mk s 0 := by
    obtain ⟨q, rfl⟩ := Quotient.exists_rep c₀
    exact hall_eq q
  have hper0 : (0 : Fin 5) ∈ Function.periodicPts f :=
    Function.mk_mem_periodicPts (by decide : 0 < 3) (by decide : f^[3] 0 = 0)
  have hper3 : (3 : Fin 5) ∈ Function.periodicPts f :=
    Function.mk_mem_periodicPts (by decide : 0 < 3) (by decide : f^[3] 3 = 3)
  have hper4 : (4 : Fin 5) ∈ Function.periodicPts f :=
    Function.mk_mem_periodicPts (by decide : 0 < 3) (by decide : f^[3] 4 = 4)
  have hsub : ({0, 3, 4} : Set (Fin 5)) ⊆
      {q : Fin 5 | Quotient.mk s q = c₀ ∧ q ∈ Function.periodicPts f} := by
    rintro q (rfl | rfl | rfl)
    · exact ⟨(hall_eq 0).trans hc₀.symm, hper0⟩
    · exact ⟨(hall_eq 3).trans hc₀.symm, hper3⟩
    · exact ⟨(hall_eq 4).trans hc₀.symm, hper4⟩
  have hcard3 : ({0, 3, 4} : Set (Fin 5)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_singleton]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  change ({0, 3, 4} : Set (Fin 5)).ncard ≤
    {q : Fin 5 | Quotient.mk (Relation.EqvGen.setoid (funcRel fun q ↦ example2Right.tr q 0)) q =
      c₀ ∧ q ∈ Function.periodicPts fun q ↦ example2Right.tr q 0}.ncard at hle
  omega

/-- Combined statement of Example 2 (`ex:PrimitiveNonSynchro`, lines 312–326) and
remark (lines 344–345). -/
theorem example2_combined :
    (IsPrimitive example2Left ∧ ¬ IsSynchronizing example2Left ∧
      deficiency (letterMap example2Left 0) = 2 ∧
      IsPermutational (letterMap example2Left 1) ∧
      ¬ SatisfiesStrongCond3 (letterMap example2Left 0)) ∧
    (IsPrimitive example2Right ∧ ¬ IsSynchronizing example2Right ∧
      deficiency (letterMap example2Right 0) = 2 ∧
      IsPermutational (letterMap example2Right 1) ∧
      IsPermutational (letterMap example2Right 2) ∧
      ¬ SatisfiesStrongCond3 (letterMap example2Right 0)) :=
  ⟨⟨example2Left_primitive, example2Left_not_synchronizing,
    example2Left_letters.1, example2Left_letters.2, example2Left_not_strongCond3_a⟩,
   ⟨example2Right_primitive, example2Right_not_synchronizing,
    example2Right_letters.1, example2Right_letters.2.1, example2Right_letters.2.2,
    example2Right_not_strongCond3_a⟩⟩

end Example2

/-! ### Non-Degenerate Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate 4-state primitive PSc-automaton with a genuine non-unitary
semiconstant letter `a = ({0, 1} → 2)` (deficiency 2) and 4-cycle `b = (0 1 2 3)`. -/
def witnessPrimitivePSc : FLTS (Fin 4) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 2
    | 0, 1 => 2
    | 0, 2 => 2
    | 0, 3 => 3
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 3
    | 1, 3 => 0

/-- Joint non-vacuity witness for `primitive_pscAutomaton_isSynchronizing` on a
composite 4-state PSc-automaton with a deficiency-2 semiconstant letter. -/
theorem witnessPrimitivePSc_joint :
    IsPScAutomaton witnessPrimitivePSc ∧
    IsPrimitive witnessPrimitivePSc ∧
    deficiency (letterMap witnessPrimitivePSc 0) = 2 ∧
    (∃ a : Fin 2, ¬ IsPermutational (letterMap witnessPrimitivePSc a)) ∧
    IsSynchronizing witnessPrimitivePSc := by
  have hpsc : IsPScAutomaton witnessPrimitivePSc := by
    rw [isPScAutomaton_iff]
    intro a
    fin_cases a
    · right
      refine (isSemiconstant_iff_exists_target (fun q ↦ letterMap witnessPrimitivePSc 0 q)).mpr ?_
      refine ⟨2, fun q ↦ ?_⟩
      rw [letterMap_apply]
      fin_cases q <;> decide
    · left
      rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
  have hdef : deficiency (letterMap witnessPrimitivePSc 0) = 2 := by
    rw [letter_deficiency_eq]; decide
  have hnp : ∃ a : Fin 2, ¬ IsPermutational (letterMap witnessPrimitivePSc a) :=
    ⟨0, by rw [letter_isPermutational_iff_def_zero, hdef]; decide⟩
  have hprim : IsPrimitive witnessPrimitivePSc := by
    refine isPrimitive_of_nontrivial_imp_all_rel (0 : Fin 4) fun ρ heqv hinv ⟨s, t, hne, hst⟩ x ↦ ?_
    have hreach23 : ∀ s t : Fin 4, s ≠ t →
        ∃ w : List (Fin 2), (witnessPrimitivePSc.mtr s w = 2 ∧
          witnessPrimitivePSc.mtr t w = 3) ∨
          (witnessPrimitivePSc.mtr s w = 3 ∧ witnessPrimitivePSc.mtr t w = 2) := by
      intro s t hne
      fin_cases s <;> fin_cases t
      · exact absurd rfl hne
      · exact ⟨[1, 1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 0], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 1], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
      · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[0], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 0], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[1], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
      · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[0], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
    obtain ⟨w, hw⟩ := hreach23 s t hne
    have h23 : ρ 2 3 := by
      have h1 := hinv.apply (wordMap_mem_transitionMonoid _ w) hst
      rw [wordMap_apply, wordMap_apply] at h1
      rcases hw with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rwa [hs, ht] at h1
      · rw [hs, ht] at h1; exact heqv.symm h1
    have h30 : ρ 3 0 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h23
      simpa [letterMap_apply, witnessPrimitivePSc] using h
    have h01 : ρ 0 1 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h30
      simpa [letterMap_apply, witnessPrimitivePSc] using h
    have h12 : ρ 1 2 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h01
      simpa [letterMap_apply, witnessPrimitivePSc] using h
    fin_cases x
    · exact heqv.refl 0
    · exact h01
    · exact heqv.trans h01 h12
    · exact heqv.symm h30
  exact ⟨hpsc, hprim, hdef, hnp, primitive_pscAutomaton_isSynchronizing hpsc hprim hnp⟩

/-- Non-degenerate 4-state primitive strongly connected PU-automaton with unitary letter
`a = (0 → 1)` and 4-cycle `b = (0 1 2 3)`. -/
def witnessPrimitivePU : FLTS (Fin 4) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 2
    | 0, 3 => 3
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 3
    | 1, 3 => 0

/-- Joint non-vacuity witness for `primitive_puAutomaton_isSynchronizing` and
`puAutomaton_isSynchronizing_iff_rystsov_stronglyConnected`. -/
theorem witnessPrimitivePU_joint :
    IsPUAutomaton witnessPrimitivePU ∧
    IsStronglyConnected witnessPrimitivePU ∧
    IsPrimitive witnessPrimitivePU ∧
    (∃ a : Fin 2, IsUnitary (letterMap witnessPrimitivePU a)) ∧
    IsSynchronizing witnessPrimitivePU := by
  have hunit0 : IsUnitary (letterMap witnessPrimitivePU 0) := by
    refine (isUnitary_iff (fun q ↦ letterMap witnessPrimitivePU 0 q)).mpr ?_
    refine ⟨0, 1, (isUnitaryPair_iff _ 0 1).mpr ⟨by decide, ?_, fun x hx ↦ ?_⟩⟩
    · rw [letterMap_apply]; rfl
    · rw [letterMap_apply]; fin_cases x <;> simp_all [witnessPrimitivePU]
  have hpu : IsPUAutomaton witnessPrimitivePU := by
    rw [isPUAutomaton_iff]
    intro a
    fin_cases a
    · exact Or.inr hunit0
    · left
      rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
  have hsc : IsStronglyConnected witnessPrimitivePU := by
    rw [isStronglyConnected_iff, isTransitive_iff]
    intro s t
    have hex : ∀ s t : Fin 4, ∃ w : List (Fin 2), witnessPrimitivePU.mtr s w = t := by
      intro s t
      fin_cases s <;> fin_cases t
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[1, 1], rfl⟩
      · exact ⟨[1, 1, 1], rfl⟩
      · exact ⟨[1, 1, 1], rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[1, 1], rfl⟩
      · exact ⟨[1, 1], rfl⟩
      · exact ⟨[1, 1, 1], rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[1, 1], rfl⟩
      · exact ⟨[1, 1, 1], rfl⟩
      · exact ⟨[], rfl⟩
    obtain ⟨w, hw⟩ := hex s t
    exact ⟨wordMap witnessPrimitivePU w, wordMap_mem_transitionMonoid _ w,
      (wordMap_apply _ _ _).trans hw⟩
  have hprim : IsPrimitive witnessPrimitivePU := by
    refine isPrimitive_of_nontrivial_imp_all_rel (0 : Fin 4) fun ρ heqv hinv ⟨s, t, hne, hst⟩ x ↦ ?_
    have hreach01 : ∀ s t : Fin 4, s ≠ t →
        ∃ w : List (Fin 2), (witnessPrimitivePU.mtr s w = 0 ∧
          witnessPrimitivePU.mtr t w = 1) ∨
          (witnessPrimitivePU.mtr s w = 1 ∧ witnessPrimitivePU.mtr t w = 0) := by
      intro s t hne
      fin_cases s <;> fin_cases t
      · exact absurd rfl hne
      · exact ⟨[], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[0, 1, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
      · exact ⟨[1, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 0, 1, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[0, 1, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 1, 1], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
      · exact ⟨[1, 1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 0, 1, 1, 1], Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨[1, 1], Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd rfl hne
    obtain ⟨w, hw⟩ := hreach01 s t hne
    have h01 : ρ 0 1 := by
      have h1 := hinv.apply (wordMap_mem_transitionMonoid _ w) hst
      rw [wordMap_apply, wordMap_apply] at h1
      rcases hw with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rwa [hs, ht] at h1
      · rw [hs, ht] at h1; exact heqv.symm h1
    have h12 : ρ 1 2 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h01
      simpa [letterMap_apply, witnessPrimitivePU] using h
    have h23 : ρ 2 3 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h12
      simpa [letterMap_apply, witnessPrimitivePU] using h
    fin_cases x
    · exact heqv.refl 0
    · exact h01
    · exact heqv.trans h01 h12
    · exact heqv.trans (heqv.trans h01 h12) h23
  exact ⟨hpu, hsc, hprim, ⟨0, hunit0⟩, primitive_puAutomaton_isSynchronizing hpu hprim ⟨0, hunit0⟩⟩

/-- Non-degenerate 3-state primitive strongly connected aperiodic (monotone) automaton. -/
def witnessPrimitiveAperiodic : FLTS (Fin 3) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, 2 => 1
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 2

/-- Joint non-vacuity witness for `primitive_aperiodic_isSynchronizing` and
`aperiodic_isSynchronizing_iff`. -/
theorem witnessPrimitiveAperiodic_joint :
    IsPrimitive witnessPrimitiveAperiodic ∧
    IsAperiodic witnessPrimitiveAperiodic ∧
    IsStronglyConnected witnessPrimitiveAperiodic ∧
    IsSynchronizing witnessPrimitiveAperiodic := by
  have hmono_letter : ∀ a : Fin 2,
      Monotone (fun q : Fin 3 ↦ letterMap witnessPrimitiveAperiodic a q) := by
    intro a x y hxy
    simp only [letterMap_apply]
    fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [witnessPrimitiveAperiodic] at hxy ⊢
  have hmono_word : ∀ w : List (Fin 2),
      Monotone (fun q : Fin 3 ↦ wordMap witnessPrimitiveAperiodic w q) := by
    intro w
    induction w with
    | nil =>
      rw [wordMap_nil]
      exact monotone_id
    | cons a w ih =>
      have hcomp : (fun q : Fin 3 ↦ wordMap witnessPrimitiveAperiodic (a :: w) q) =
          (fun q : Fin 3 ↦ wordMap witnessPrimitiveAperiodic w q) ∘
            (fun q : Fin 3 ↦ letterMap witnessPrimitiveAperiodic a q) := by
        funext q; rw [wordMap_cons]; rfl
      rw [hcomp]
      exact ih.comp (hmono_letter a)
  have hap : IsAperiodic witnessPrimitiveAperiodic := by
    rw [isAperiodic_iff]
    refine ((isAperiodicMonoid_tfae (transitionMonoid witnessPrimitiveAperiodic)).out 1 2).mpr ?_
    intro f hfM q d hd hfd
    rcases (mem_transitionMonoid_iff witnessPrimitiveAperiodic).mp hfM with ⟨w, rfl⟩
    let ff : Fin 3 → Fin 3 := fun x ↦ wordMap witnessPrimitiveAperiodic w x
    have hm : Monotone ff := hmono_word w
    change ff^[d] q = q at hfd
    change ff q = q
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ff^[d] q ≤ ff q := by
        have hstep : ∀ k : ℕ, ff^[k + 1] q ≤ ff q := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact (hm ih).trans (hm (le_of_lt hlt))
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        exact hstep k
      exact not_lt_of_ge hle (hfd.symm ▸ hlt)
    · have hge : ff q ≤ ff^[d] q := by
        have hstep : ∀ k : ℕ, ff q ≤ ff^[k + 1] q := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact (hm (le_of_lt hgt)).trans (hm ih)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
        exact hstep k
      exact not_lt_of_ge hge (hfd.symm ▸ hgt)
  have hprim : IsPrimitive witnessPrimitiveAperiodic := by
    refine isPrimitive_of_nontrivial_imp_all_rel (0 : Fin 3) fun ρ heqv hinv ⟨s, t, hne, hst⟩ x ↦ ?_
    have h01 : ρ 0 1 := by
      fin_cases s <;> fin_cases t
      · exact absurd rfl hne
      · exact hst
      · have h := hinv.apply (letterMap_mem_transitionMonoid _ 0) hst
        simpa [letterMap_apply, witnessPrimitiveAperiodic] using h
      · exact heqv.symm hst
      · exact absurd rfl hne
      · have h := hinv.apply (letterMap_mem_transitionMonoid _ 0) hst
        simpa [letterMap_apply, witnessPrimitiveAperiodic] using h
      · have h := hinv.apply (letterMap_mem_transitionMonoid _ 0) hst
        exact heqv.symm (by simpa [letterMap_apply, witnessPrimitiveAperiodic] using h)
      · have h := hinv.apply (letterMap_mem_transitionMonoid _ 0) hst
        exact heqv.symm (by simpa [letterMap_apply, witnessPrimitiveAperiodic] using h)
      · exact absurd rfl hne
    have h12 : ρ 1 2 := by
      have h := hinv.apply (letterMap_mem_transitionMonoid _ 1) h01
      simpa [letterMap_apply, witnessPrimitiveAperiodic] using h
    fin_cases x
    · exact heqv.refl 0
    · exact h01
    · exact heqv.trans h01 h12
  have hsc : IsStronglyConnected witnessPrimitiveAperiodic := by
    rw [isStronglyConnected_iff, isTransitive_iff]
    intro s t
    have hex : ∀ s t : Fin 3, ∃ w : List (Fin 2), witnessPrimitiveAperiodic.mtr s w = t := by
      intro s t
      fin_cases s <;> fin_cases t
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[1, 1], rfl⟩
      · exact ⟨[0], rfl⟩
      · exact ⟨[], rfl⟩
      · exact ⟨[1], rfl⟩
      · exact ⟨[0, 0], rfl⟩
      · exact ⟨[0], rfl⟩
      · exact ⟨[], rfl⟩
    obtain ⟨w, hw⟩ := hex s t
    exact ⟨wordMap witnessPrimitiveAperiodic w, wordMap_mem_transitionMonoid _ w,
      (wordMap_apply _ _ _).trans hw⟩
  exact ⟨hprim, hap, hsc, primitive_aperiodic_isSynchronizing (by simp) hprim hap⟩

/-- Non-degenerate 5-state circular automaton with prime state count, full 5-cycle `b`,
and unitary letter `a = (0 → 1)`. -/
def witnessPrimeCycle : FLTS (Fin 5) (Fin 2) where
  tr q a := match a, q with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 2
    | 0, 3 => 3
    | 0, 4 => 4
    | 1, 0 => 1
    | 1, 1 => 2
    | 1, 2 => 3
    | 1, 3 => 4
    | 1, 4 => 0

/-- Joint non-vacuity witness for `corollary_prime_fullCycle` on 5 states. -/
theorem witnessPrimeCycle_joint :
    (Fintype.card (Fin 5)).Prime ∧
    (∃ f ∈ transitionMonoid witnessPrimeCycle, IsFullCycle f) ∧
    (∃ a : Fin 2, ¬ IsPermutational (letterMap witnessPrimeCycle a)) ∧
    IsPrimitive witnessPrimeCycle ∧
    IsSynchronizing witnessPrimeCycle := by
  have hp : (Fintype.card (Fin 5)).Prime := by decide
  have hbij1 : Function.Bijective (fun q : Fin 5 ↦ witnessPrimeCycle.tr q 1) := by
    have hperm : IsPermutational (letterMap witnessPrimeCycle 1) := by
      rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
    have hEq : (fun q : Fin 5 ↦ letterMap witnessPrimeCycle 1 q) =
        fun q ↦ witnessPrimeCycle.tr q 1 := funext (letterMap_apply witnessPrimeCycle 1)
    exact hEq ▸ (isPermutational_iff _).mp hperm
  let c : Equiv.Perm (Fin 5) := Equiv.ofBijective _ hbij1
  have hcyc : ∃ f ∈ transitionMonoid witnessPrimeCycle, IsFullCycle f := by
    refine ⟨letterMap witnessPrimeCycle 1, letterMap_mem_transitionMonoid _ 1, ?_⟩
    refine (isFullCycle_iff (fun q ↦ letterMap witnessPrimeCycle 1 q)).mpr
      ⟨c, (funext (letterMap_apply witnessPrimeCycle 1)).symm, fun x y ↦ ?_⟩
    have hc_pow : ∀ k : ℕ, ∀ z : Fin 5, (c ^ k) z = (fun q ↦ witnessPrimeCycle.tr q 1)^[k] z := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih =>
        intro z
        rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
        rfl
    have hstep : ∀ x y : Fin 5, ∃ k : ℕ, (fun q ↦ witnessPrimeCycle.tr q 1)^[k] x = y := by
      intro x y
      fin_cases x <;> fin_cases y
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨0, rfl⟩
    obtain ⟨k, hk⟩ := hstep x y
    exact ⟨k, (hc_pow k x).trans hk⟩
  have hnp : ∃ a : Fin 2, ¬ IsPermutational (letterMap witnessPrimeCycle a) := by
    refine ⟨0, ?_⟩
    rw [letter_isPermutational_iff_def_zero, letter_deficiency_eq]; decide
  have hcor := corollary_prime_fullCycle hp hcyc
  exact ⟨hp, hcyc, hnp, hcor.1, hcor.2.mpr hnp⟩

end NonVacuityWitnesses

end Papers.arxiv_2307_01302
