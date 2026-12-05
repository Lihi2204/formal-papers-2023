module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pamela E. Harris, Jan Kretschmann, J.
   Carlos Martínez Mori, "Lucky Cars and the Quicksort Algorithm", arXiv:2306.13065 (v1),
   https://arxiv.org/abs/2306.13065v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13065.CompetingCars
public import Papers.arxiv_2306_13065.QuicksortAnalysis

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Competing-Car Recurrence Proof of the Main Equality

Building on `CompetingCars` and `QuicksortAnalysis`, this module enumerates
`M_n = firstCompetingPrefs n`, derives the mixed first-order and second-order recurrences for
`L_n = nearlyLuckyCount n`, and proves `L_n = A_n = n! Q_n` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `card_firstCompeting_eq_second_last`, `card_firstCompeting_eq_second_of_lt`,
  `card_firstCompeting_eq_second_three_zero_ne`, `card_firstCompeting_eq_second_ne_pred_factorial`,
  `card_firstCompeting_eq_second`, `firstCompetingNeSecondEquiv`,
  `val_firstCompetingNeSecondEquiv_symm_snd`, `card_firstCompeting_ne_second`,
  `card_firstCompetingPrefs`:
  enumeration `|M_n| = n * |M_{n - 1}| + 2 * (n - 1)!` (Equation (8)) and fixed-`k` subcase
  refutation.
* `nearlyLuckyCount_eq_add_firstCompeting`, `satisfiesMainRecurrence_nearlyLuckyCount`,
  `nearlyLuckyCount_secondOrder_nat`, `nearlyLuckyCount_eq_quicksortTotalComparisons`,
  `nearlyLuckyCount_eq_quicksortTotalComparisons_all`,
  `nearlyLuckyCount_cast_eq_factorial_mul_expected`, `nearlyLuckyCount_cast_eq_harmonic`,
  `nearlyLuckyCount_two`, `nearlyLuckyCount_three`, `nearlyLuckyCount_four`,
  `card_competing_two`, `card_competing_three`, `card_competing_four`:
  recurrences for `L_n` (Equations (9) and (5)), Theorem 1 (`L_n = A_n = n! Q_n`), and checks.

## Source correspondence

* `arxivVersion.tex` (`arXiv:2306.13065v1`, Section 2, lines
  294–384):
  - Lines 347–368, Equation (8): `card_firstCompeting_eq_second_last`,
    `card_firstCompeting_eq_second_of_lt`, `card_firstCompeting_eq_second`,
    `firstCompetingNeSecondEquiv`, `card_firstCompeting_ne_second`, `card_firstCompetingPrefs`.
  - Lines 370–384, Equations (9) and (5):
    `nearlyLuckyCount_eq_add_firstCompeting`, `satisfiesMainRecurrence_nearlyLuckyCount`,
    `nearlyLuckyCount_secondOrder_nat`.
  - Lines 295–322, Theorem 1:
    `nearlyLuckyCount_eq_quicksortTotalComparisons`,
    `nearlyLuckyCount_cast_eq_factorial_mul_expected`, `nearlyLuckyCount_cast_eq_harmonic`.

## Formalization notes

* In `arXiv:2306.13065v1`, Section 2, lines 355–356 (`a_1 = a_2 = k < n` in `M_n`), omitting
  spots `k` and `k + 1` leaves `n - 2` spots and `(n - 2)!` lists per fixed `k < n`
  (`card_firstCompeting_eq_second_of_lt`), not `(n - 1)!`
  (`card_firstCompeting_eq_second_three_zero_ne` at `n = 3, k = 0` and
  `card_firstCompeting_eq_second_ne_pred_factorial` for `n ≥ 3`). Summing over the `n - 1`
  values `k < n` yields `(n - 1)(n - 2)! = (n - 1)!`, leaving `2(n - 1)!`
  (`card_firstCompeting_eq_second`), Equation (8), and Theorem 1 unchanged.
-/

public section

namespace Papers.arxiv_2306_13065

/-! ### Enumeration of `M_n` -/

section EnumerateFirst

private theorem not_isLuckyPrefCar_one_of_eq {m : ℕ} {α : Fin (m + 2) → Fin (m + 2)}
    (heq : α 0 = α 1) : ¬ IsLuckyPrefCar α 1 := by
  have hpark0 : parkPrefCar? α ⟨0, by omega⟩ = some (α 0) := by
    rw [parkPrefCar?_eq_some_iff, occupiedPrefix_zero]
    have h0' : α ⟨0, by omega⟩ = α 0 := rfl
    rw [h0']
    exact ⟨le_rfl, Finset.notMem_empty _, fun _ hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩
  have hocc1 : occupiedPrefix α 1 = {α 0} := by
    rw [occupiedPrefix_succ_eq_some hpark0, occupiedPrefix_zero]
    simp
  have h1eq : (1 : Fin (m + 2)) = ⟨1, by omega⟩ :=
    Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
  intro h
  rw [h1eq, isLuckyPrefCar_iff_notMem] at h
  apply h
  change α ⟨1, by omega⟩ ∈ occupiedPrefix α 1
  rw [hocc1, Finset.mem_singleton, ← h1eq, heq]

private theorem all_tail_lucky_of_occupiedPrefix_two {m : ℕ} {α : Fin (m + 2) → Fin (m + 2)}
    {S : Finset (Fin (m + 2))} (hS : occupiedPrefix α 2 = S)
    (hinj : Function.Injective (fun i : Fin m ↦ α i.succ.succ))
    (havoid : ∀ i : Fin m, α i.succ.succ ∉ S) :
    ∀ i : Fin m, IsLuckyPrefCar α i.succ.succ := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [isLuckyPrefCar_iff_notMem, mem_occupiedPrefix_iff α i.succ.succ.isLt.le]
    rintro ⟨c, hc, hpark⟩
    have hc_lt : c.1 < i.1 + 2 := hc
    by_cases hc2 : c.1 < 2
    · have hmem : α i.succ.succ ∈ occupiedPrefix α 2 :=
        (mem_occupiedPrefix_iff α (by omega) (α i.succ.succ)).mpr ⟨c, hc2, hpark⟩
      exact havoid i (hS ▸ hmem)
    · let j : Fin m := ⟨c.1 - 2, by omega⟩
      have hj_val : j.1 = c.1 - 2 := rfl
      have hjc : c = j.succ.succ := Fin.ext (by change c.1 = j.1 + 1 + 1; omega)
      have hji : j < i := Fin.lt_def.mpr (by omega)
      have hlj := ih j hji
      rw [hjc, (isLuckyPrefCar_def α j.succ.succ).mp hlj, Option.some.injEq] at hpark
      exact hji.ne (hinj hpark)

private theorem mem_firstCompeting_of_eq_second_avoid {m : ℕ} {α : Fin (m + 2) → Fin (m + 2)}
    {S : Finset (Fin (m + 2))} (heq01 : α 0 = α 1)
    (hS : occupiedPrefix α 2 = S)
    (hinj : Function.Injective (fun i : Fin m ↦ α i.succ.succ))
    (havoid : ∀ i : Fin m, α i.succ.succ ∉ S) :
    α ∈ firstCompetingPrefs (m + 2) := by
  have h0 : IsLuckyPrefCar α 0 := isLuckyPrefCar_zero α (Nat.succ_pos _)
  have h1 : ¬ IsLuckyPrefCar α 1 := not_isLuckyPrefCar_one_of_eq heq01
  have htail := all_tail_lucky_of_occupiedPrefix_two hS hinj havoid
  have hlucky : luckyCars α = Finset.univ.erase 1 := by
    ext x
    rw [mem_luckyCars, Finset.mem_erase]
    refine ⟨fun hx ↦ ⟨fun hx1 ↦ h1 (hx1 ▸ hx), Finset.mem_univ x⟩, fun ⟨hx1, _⟩ ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · exact h0
    · rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨i, rfl⟩
      · exact absurd rfl hx1
      · exact htail i
  have hcount : luckyCount α = m + 1 := by
    rw [luckyCount_def, hlucky, Finset.card_erase_of_mem (Finset.mem_univ 1),
      Finset.card_univ, Fintype.card_fin]
    omega
  refine mem_firstCompetingPrefs_succ.mpr
    ⟨?_, (isCompetingCar_iff α 0).mpr ⟨1, Fin.zero_lt_one.ne', heq01.symm⟩⟩
  rw [mem_nearlyLuckyPrefs]
  push_cast
  omega

private theorem card_filter_eq_second_avoid {m : ℕ} (a₀ a₁ : Fin (m + 2))
    (S : Finset (Fin (m + 2))) :
    (Finset.univ.filter fun α : Fin (m + 2) → Fin (m + 2) ↦
        α 0 = a₀ ∧ α 1 = a₁ ∧
          Function.Injective (fun i : Fin m ↦ α i.succ.succ) ∧
          ∀ i : Fin m, α i.succ.succ ∉ S).card =
      Sᶜ.card.descFactorial m := by
  classical
  let e :
      { α : Fin (m + 2) → Fin (m + 2) //
        α ∈ Finset.univ.filter fun α : Fin (m + 2) → Fin (m + 2) ↦
          α 0 = a₀ ∧ α 1 = a₁ ∧
            Function.Injective (fun i : Fin m ↦ α i.succ.succ) ∧
            ∀ i : Fin m, α i.succ.succ ∉ S } ≃
        (Fin m ↪ { x : Fin (m + 2) // x ∉ S }) :=
    { toFun := fun α ↦
        have hα := (Finset.mem_filter.mp α.2).2
        ⟨fun i ↦ ⟨α.1 i.succ.succ, hα.2.2.2 i⟩, fun i j hij ↦
          hα.2.2.1 (congrArg Subtype.val hij)⟩
      invFun := fun f ↦
        ⟨Fin.cases a₀ (Fin.cases a₁ fun i ↦ (f i).1),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            rfl, rfl,
            fun i j hij ↦ by
              change (f i).1 = (f j).1 at hij
              exact f.injective (Subtype.ext hij),
            fun i ↦ (f i).2⟩⟩
      left_inv := fun α ↦ by
        rcases α with ⟨α, hmem⟩
        have hα := (Finset.mem_filter.mp hmem).2
        apply Subtype.ext
        funext x
        refine Fin.cases ?_ (fun y ↦ Fin.cases ?_ (fun i ↦ rfl) y) x
        · exact hα.1.symm
        · exact hα.2.1.symm
      right_inv := fun f ↦ by
        ext i
        rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_embedding_eq, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_coe] at hc
  rw [hc, Finset.card_compl, Fintype.card_fin]

private theorem occupiedPrefix_two_of_eq_last {m : ℕ} {α : Fin (m + 2) → Fin (m + 2)}
    (h0 : α 0 = Fin.last (m + 1)) (h1 : α 1 = Fin.last (m + 1)) :
    occupiedPrefix α 2 = {Fin.last (m + 1)} := by
  have h0' : α ⟨0, by omega⟩ = Fin.last (m + 1) := h0
  have h1' : α ⟨1, by omega⟩ = Fin.last (m + 1) := by
    have heq : (⟨1, by omega⟩ : Fin (m + 2)) = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
    rw [heq, h1]
  have hpark0 : parkPrefCar? α ⟨0, by omega⟩ = some (Fin.last (m + 1)) := by
    rw [parkPrefCar?_eq_some_iff, occupiedPrefix_zero, h0']
    exact ⟨le_rfl, Finset.notMem_empty _, fun _ hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩
  have hocc1 : occupiedPrefix α 1 = {Fin.last (m + 1)} := by
    rw [occupiedPrefix_succ_eq_some hpark0, occupiedPrefix_zero]
    simp
  have hpark1 : parkPrefCar? α ⟨1, by omega⟩ = none := by
    rw [parkPrefCar?_eq_none_iff, hocc1, h1']
    intro s hs
    have hs_eq : s = Fin.last (m + 1) := le_antisymm (Fin.le_last s) hs
    rw [hs_eq]
    exact Finset.mem_singleton_self _
  rw [occupiedPrefix_succ_eq_none hpark1, hocc1]

private theorem occupiedPrefix_two_of_eq_lt {m : ℕ} {α : Fin (m + 2) → Fin (m + 2)}
    {k : Fin (m + 2)} (hk : k.1 + 1 < m + 2) (h0 : α 0 = k) (h1 : α 1 = k) :
    occupiedPrefix α 2 = {k, ⟨k.1 + 1, hk⟩} := by
  let k1 : Fin (m + 2) := ⟨k.1 + 1, hk⟩
  have h0' : α ⟨0, by omega⟩ = k := h0
  have h1' : α ⟨1, by omega⟩ = k := by
    have heq : (⟨1, by omega⟩ : Fin (m + 2)) = 1 :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
    rw [heq, h1]
  have hpark0 : parkPrefCar? α ⟨0, by omega⟩ = some k := by
    rw [parkPrefCar?_eq_some_iff, occupiedPrefix_zero, h0']
    exact ⟨le_rfl, Finset.notMem_empty _, fun _ hle hlt ↦ absurd hle (not_le_of_gt hlt)⟩
  have hocc1 : occupiedPrefix α 1 = {k} := by
    rw [occupiedPrefix_succ_eq_some hpark0, occupiedPrefix_zero]
    simp
  have hpark1 : parkPrefCar? α ⟨1, by omega⟩ = some k1 := by
    rw [parkPrefCar?_eq_some_iff, hocc1, h1']
    refine ⟨?_, ?_, fun t hkt htk1 ↦ ?_⟩
    · exact Fin.le_def.mpr (Nat.le_succ k.1)
    · rw [Finset.mem_singleton]
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [k1] at hv
      omega
    · have hle' : k.1 ≤ t.1 := Fin.le_def.mp hkt
      have hlt' : t.1 < k.1 + 1 := Fin.lt_def.mp htk1
      exact Finset.mem_singleton.mpr (Fin.ext (by omega))
  rw [occupiedPrefix_succ_eq_some hpark1, hocc1]
  exact Finset.pair_comm k1 k

private theorem card_firstCompeting_eq_second_last_add_two (m : ℕ) :
    ((firstCompetingPrefs (m + 2)).filter fun α ↦
        α 0 = Fin.last (m + 1) ∧ α 1 = Fin.last (m + 1)).card =
      (m + 1).factorial := by
  classical
  have hfilt :
      ((firstCompetingPrefs (m + 2)).filter fun α ↦
          α 0 = Fin.last (m + 1) ∧ α 1 = Fin.last (m + 1)) =
        Finset.univ.filter fun α : Fin (m + 2) → Fin (m + 2) ↦
          α 0 = Fin.last (m + 1) ∧ α 1 = Fin.last (m + 1) ∧
            Function.Injective (fun i : Fin m ↦ α i.succ.succ) ∧
            ∀ i : Fin m, α i.succ.succ ∉ ({Fin.last (m + 1)} : Finset (Fin (m + 2))) := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hα, h0, h1⟩
      obtain ⟨hαL, _⟩ := mem_firstCompetingPrefs_succ.mp hα
      obtain ⟨hneq0, hinj2⟩ := injective_on_ne_of_competing_pair hαL (i₀ := 0) (i₁ := 1)
        Fin.zero_ne_one (h0.trans h1.symm)
      refine ⟨h0, h1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have h := hinj2 i.succ.succ j.succ.succ (Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h))
          (Fin.succ_ne_zero _) (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h)) hij
        exact Fin.succ_injective _ (Fin.succ_injective _ h)
      · rw [← h0]
        exact hneq0 i.succ.succ (Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h))
    · rintro ⟨h0, h1, hinj, havoid⟩
      refine ⟨mem_firstCompeting_of_eq_second_avoid (h0.trans h1.symm)
        (occupiedPrefix_two_of_eq_last h0 h1) hinj ?_, h0, h1⟩
      intro i hi
      exact havoid i (Finset.mem_singleton.mp hi)
  rw [hfilt, card_filter_eq_second_avoid]
  have hcompl : ({Fin.last (m + 1)} : Finset (Fin (m + 2)))ᶜ.card = m + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    omega
  rw [hcompl, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_self_right, mul_comm,
    ← Nat.factorial_succ]

/-- Subcase `α 0 = α 1 = n - 1` (last spot): there are `(n - 1)!` preference lists in
`firstCompetingPrefs n` with `α 0 = α 1 = n - 1`. -/
theorem card_firstCompeting_eq_second_last {n : ℕ} (hn : 2 ≤ n) :
    ((firstCompetingPrefs n).filter fun α ↦
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = ⟨n - 1, by omega⟩ ∧
          α ⟨1, hn⟩ = ⟨n - 1, by omega⟩).card =
      (n - 1).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
  have h1 : (⟨1, hn⟩ : Fin (m + 2)) = 1 :=
    Fin.ext (by simp [Nat.mod_eq_of_lt hn])
  have hl : (⟨m + 2 - 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (by simp)
  have hs : m + 2 - 1 = m + 1 := by omega
  have hfilt :
      ((firstCompetingPrefs (m + 2)).filter fun α ↦
          α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = ⟨m + 2 - 1, by omega⟩ ∧
            α ⟨1, hn⟩ = ⟨m + 2 - 1, by omega⟩) =
        (firstCompetingPrefs (m + 2)).filter fun α ↦
          α 0 = Fin.last (m + 1) ∧ α 1 = Fin.last (m + 1) := by
    simp only [h0, h1, hl]
  rw [hfilt, hs]
  exact card_firstCompeting_eq_second_last_add_two m

private theorem card_firstCompeting_eq_second_of_lt_add_two (m : ℕ) {k : Fin (m + 2)}
    (hk : k.1 + 1 < m + 2) :
    ((firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 = k ∧ α 1 = k).card = m.factorial := by
  classical
  let k1 : Fin (m + 2) := ⟨k.1 + 1, hk⟩
  let S : Finset (Fin (m + 2)) := {k, k1}
  have hk_ne : k ≠ k1 := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [k1] at hv
    omega
  have hfilt :
      ((firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 = k ∧ α 1 = k) =
        Finset.univ.filter fun α : Fin (m + 2) → Fin (m + 2) ↦
          α 0 = k ∧ α 1 = k ∧
            Function.Injective (fun i : Fin m ↦ α i.succ.succ) ∧
            ∀ i : Fin m, α i.succ.succ ∉ S := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hα, h0, h1⟩
      obtain ⟨hαL, _⟩ := mem_firstCompetingPrefs_succ.mp hα
      obtain ⟨hneq0, hinj2⟩ := injective_on_ne_of_competing_pair hαL (i₀ := 0) (i₁ := 1)
        Fin.zero_ne_one (h0.trans h1.symm)
      have h1_unlucky : ¬ IsLuckyPrefCar α 1 := not_isLuckyPrefCar_one_of_eq (h0.trans h1.symm)
      have hcount : luckyCount α = m + 1 := by
        have h' := (mem_nearlyLuckyPrefs_iff_of_one_le (by omega)).mp hαL
        simpa using h'
      have hsub : luckyCars α ⊆ Finset.univ.erase 1 := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun hx1 ↦ h1_unlucky (hx1 ▸ mem_luckyCars.mp hx),
          Finset.mem_univ x⟩
      have heq_cars : luckyCars α = Finset.univ.erase 1 := by
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, Fintype.card_fin]
        rw [← luckyCount_def]
        omega
      have htail_lucky : ∀ i : Fin m, IsLuckyPrefCar α i.succ.succ := fun i ↦ by
        rw [← mem_luckyCars, heq_cars, Finset.mem_erase]
        exact ⟨fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h), Finset.mem_univ _⟩
      have hocc2 := occupiedPrefix_two_of_eq_lt hk h0 h1
      refine ⟨h0, h1, fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
      · have h := hinj2 i.succ.succ j.succ.succ (Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h))
          (Fin.succ_ne_zero _) (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h)) hij
        exact Fin.succ_injective _ (Fin.succ_injective _ h)
      · rw [← h0]
        exact hneq0 i.succ.succ (Fin.succ_ne_zero _)
          (fun h ↦ Fin.succ_ne_zero _ (Fin.succ_injective _ h))
      · intro hik1
        have hnotmem := (isLuckyPrefCar_iff_notMem α i.succ.succ).mp (htail_lucky i)
        have hmono : occupiedPrefix α 2 ⊆ occupiedPrefix α i.succ.succ.1 :=
          occupiedPrefix_mono α (by simp)
        have hk1_mem : k1 ∈ occupiedPrefix α 2 := by
          rw [hocc2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k1)
        exact hnotmem (hik1 ▸ hmono hk1_mem)
    · rintro ⟨h0, h1, hinj, havoid⟩
      refine ⟨mem_firstCompeting_of_eq_second_avoid (h0.trans h1.symm)
        (occupiedPrefix_two_of_eq_lt hk h0 h1) hinj ?_, h0, h1⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hik | hik1
      · exact (havoid i).1 hik
      · exact (havoid i).2 (Finset.mem_singleton.mp hik1)
  rw [hfilt, card_filter_eq_second_avoid]
  have hcompl : Sᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hk_ne]
    omega
  rw [hcompl, Nat.descFactorial_self]

/-- Subcase `α 0 = α 1 = k` with `k + 1 < n`: there are `(n - 2)!` preference lists in
`firstCompetingPrefs n` with `α 0 = α 1 = k`. -/
theorem card_firstCompeting_eq_second_of_lt {n : ℕ} (hn : 2 ≤ n) {k : Fin n} (hk : k.1 + 1 < n) :
    ((firstCompetingPrefs n).filter fun α ↦
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = k ∧ α ⟨1, hn⟩ = k).card =
      (n - 2).factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
  have h1 : (⟨1, hn⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt hn])
  have hs : m + 2 - 2 = m := by omega
  have hfilt :
      ((firstCompetingPrefs (m + 2)).filter fun α ↦
          α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = k ∧ α ⟨1, hn⟩ = k) =
        (firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 = k ∧ α 1 = k := by
    simp only [h0, h1]
  rw [hfilt, hs]
  exact card_firstCompeting_eq_second_of_lt_add_two m hk

/-- Counterexample for `n = 3` and `k = 0`: the fiber of `firstCompetingPrefs 3` with
`α 0 = 0 ∧ α 1 = 0` has cardinality `(3 - 2)! = 1`, which does not equal `(3 - 1)! = 2`. -/
theorem card_firstCompeting_eq_second_three_zero_ne :
    ((firstCompetingPrefs 3).filter fun α ↦ α 0 = 0 ∧ α 1 = 0).card ≠ (3 - 1).factorial := by
  have hc := card_firstCompeting_eq_second_of_lt (n := 3) (by decide) (k := (0 : Fin 3)) (by decide)
  have h0 : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (by decide : 2 ≤ 3)⟩ : Fin 3) = 0 := by decide
  have h1 : (⟨1, (by decide : 2 ≤ 3)⟩ : Fin 3) = 1 := by decide
  rw [h0, h1] at hc
  rw [hc]
  decide

/-- For every `n ≥ 3` and every `k` with `k.1 + 1 < n`, the fixed-`k` fiber cardinality `(n - 2)!`
is strictly less than `(n - 1)!`. -/
theorem card_firstCompeting_eq_second_ne_pred_factorial {n : ℕ} (hn : 3 ≤ n) {k : Fin n}
    (hk : k.1 + 1 < n) :
    ((firstCompetingPrefs n).filter fun α ↦
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two (by omega)⟩ = k ∧
          α ⟨1, by omega⟩ = k).card ≠
      (n - 1).factorial := by
  rw [card_firstCompeting_eq_second_of_lt (by omega) hk]
  have hmul : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
    simpa [show n - 1 - 1 = n - 2 by omega] using
      (Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)).symm
  have hpos : 0 < (n - 2).factorial := Nat.factorial_pos (n - 2)
  have hlt : (n - 2).factorial < (n - 1) * (n - 2).factorial := by
    calc (n - 2).factorial = 1 * (n - 2).factorial := (one_mul _).symm
      _ < (n - 1) * (n - 2).factorial := Nat.mul_lt_mul_of_pos_right (by omega) hpos
  rw [hmul]
  exact hlt.ne

/-- Combined count for the case `α 0 = α 1` (`j = 2`):
`((firstCompetingPrefs n).filter fun α ↦ α 0 = α 1).card = 2 * (n - 1)!` for `n ≥ 2`. -/
theorem card_firstCompeting_eq_second {n : ℕ} (hn : 2 ≤ n) :
    ((firstCompetingPrefs n).filter fun α ↦
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ = α ⟨1, hn⟩).card =
      2 * (n - 1).factorial := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  let lastSpot : Fin n := ⟨n - 1, by omega⟩
  let F : Fin n → Finset (Fin n → Fin n) := fun k ↦
    (firstCompetingPrefs n).filter fun α ↦ α i₀ = k ∧ α i₁ = k
  have hbi :
      ((firstCompetingPrefs n).filter fun α ↦ α i₀ = α i₁) = Finset.univ.biUnion F := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, F]
    constructor
    · rintro ⟨hα, heq⟩
      exact ⟨α i₀, hα, rfl, heq.symm⟩
    · rintro ⟨k, hα, h0, h1⟩
      exact ⟨hα, h0.trans h1.symm⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) F := by
    intro k₁ _ k₂ _ hk12
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro α h1 h2
    have hk1 := (Finset.mem_filter.mp h1).2.1
    have hk2 := (Finset.mem_filter.mp h2).2.1
    exact hk12 (hk1.symm.trans hk2)
  rw [hbi, Finset.card_biUnion hdisj]
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (F k).card) (Finset.mem_univ lastSpot)]
  have hlast : (F lastSpot).card = (n - 1).factorial :=
    card_firstCompeting_eq_second_last hn
  have hrest : ∀ k ∈ (Finset.univ : Finset (Fin n)).erase lastSpot,
      (F k).card = (n - 2).factorial := by
    intro k hk
    have hkne : k ≠ lastSpot := (Finset.mem_erase.mp hk).1
    have hklt : k.1 + 1 < n := by
      have hval_ne : k.1 ≠ n - 1 := fun hv ↦ hkne (Fin.ext hv)
      omega
    exact card_firstCompeting_eq_second_of_lt hn hklt
  rw [hlast, Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ lastSpot), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfac : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
    simpa [show n - 1 - 1 = n - 2 by omega] using Nat.mul_factorial_pred (by omega : n - 1 ≠ 0)
  rw [hfac, two_mul, add_comm]

private def firstCompetingNeSecondTo (m : ℕ)
    (p : Fin (m + 2) × { β : Fin (m + 1) → Fin (m + 1) // β ∈ firstCompetingPrefs (m + 1) }) :
    { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 } :=
  let α : Fin (m + 2) → Fin (m + 2) := Fin.insertNth 1 p.1 (p.1.succAbove ∘ p.2.1)
  have hα_at : ∀ i : Fin (m + 1), α ((1 : Fin (m + 2)).succAbove i) = p.1.succAbove (p.2.1 i) :=
    fun i ↦
      Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 2)) 1 p.1 (p.1.succAbove ∘ p.2.1) i
  have hα0 : α 0 = p.1.succAbove (p.2.1 0) := by
    simpa using hα_at 0
  have hα1 : α 1 = p.1 :=
    Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) 1 p.1 (p.1.succAbove ∘ p.2.1)
  have hβ := mem_firstCompetingPrefs_succ.mp p.2.2
  ⟨α,
    mem_firstCompetingPrefs_succ.mpr
      ⟨by
        rw [mem_nearlyLuckyPrefs, luckyCount_insertNth_one_succAbove]
        have hβL := mem_nearlyLuckyPrefs.mp hβ.1
        push_cast
        omega,
      by
        obtain ⟨j, hj0, hjβ⟩ := (isCompetingCar_iff p.2.1 0).mp hβ.2
        refine (isCompetingCar_iff α 0).mpr ⟨(1 : Fin (m + 2)).succAbove j, ?_, ?_⟩
        · change (1 : Fin (m + 2)).succAbove j ≠ (1 : Fin (m + 2)).succAbove 0
          exact Fin.succAbove_right_injective.ne hj0
        · rw [hα_at j, hα0, hjβ]⟩,
    by
      rw [hα0, hα1]
      exact Fin.succAbove_ne p.1 (p.2.1 0)⟩

private theorem firstCompetingNeSecond_ne_one {m : ℕ}
    (p : { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 })
    (i : Fin (m + 1)) : p.1 ((1 : Fin (m + 2)).succAbove i) ≠ p.1 1 := by
  have hα := mem_firstCompetingPrefs_succ.mp p.2.1
  have hno1 : ¬ IsCompetingCar p.1 1 :=
    not_isCompetingCar_of_ne_of_mem_nearlyLuckyPrefs hα.1 hα.2 p.2.2.symm
  intro heq
  exact hno1
    ((isCompetingCar_iff p.1 1).mpr ⟨(1 : Fin (m + 2)).succAbove i, Fin.succAbove_ne 1 i, heq⟩)

private def firstCompetingNeSecondInv (m : ℕ)
    (p : { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 }) :
    Fin (m + 2) × { β : Fin (m + 1) → Fin (m + 1) // β ∈ firstCompetingPrefs (m + 1) } :=
  let β : Fin (m + 1) → Fin (m + 1) :=
    fun i ↦
      (finSuccAboveEquiv (p.1 1)).symm
        ⟨p.1 ((1 : Fin (m + 2)).succAbove i), firstCompetingNeSecond_ne_one p i⟩
  have h_at : ∀ t : Fin (m + 1),
      (p.1 1).succAbove (β t) = p.1 ((1 : Fin (m + 2)).succAbove t) := fun t ↦ by
    have h := congrArg Subtype.val
      ((finSuccAboveEquiv (p.1 1)).apply_symm_apply
        ⟨p.1 ((1 : Fin (m + 2)).succAbove t), firstCompetingNeSecond_ne_one p t⟩)
    rw [finSuccAboveEquiv_apply] at h
    exact h
  have hrec : Fin.insertNth 1 (p.1 1) ((p.1 1).succAbove ∘ β) = p.1 := by
    funext x
    refine Fin.succAboveCases 1 ?_ (fun i ↦ ?_) x
    · exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) 1 (p.1 1) ((p.1 1).succAbove ∘ β)
    · rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 2)) 1 (p.1 1)
        ((p.1 1).succAbove ∘ β) i]
      exact h_at i
  have hα := mem_firstCompetingPrefs_succ.mp p.2.1
  have hβL : β ∈ nearlyLuckyPrefs (m + 1) := by
    rw [mem_nearlyLuckyPrefs]
    have hluc := luckyCount_insertNth_one_succAbove (p.1 1) β
    rw [hrec] at hluc
    have hαL := mem_nearlyLuckyPrefs.mp hα.1
    push_cast at hαL ⊢
    omega
  have hβ_comp : IsCompetingCar β 0 := by
    obtain ⟨k, hk0, hkα⟩ := (isCompetingCar_iff p.1 0).mp hα.2
    have hk1 : k ≠ 1 := fun hk1 ↦ p.2.2 (hkα.symm.trans (congrArg p.1 hk1))
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk1
    have hj0 : j ≠ 0 := by
      intro hj0
      apply hk0
      rw [hj0]
      rfl
    refine (isCompetingCar_iff β 0).mpr ⟨j, hj0, (p.1 1).succAbove_right_injective ?_⟩
    rw [h_at j, h_at 0]
    exact hkα
  (p.1 1, ⟨β, mem_firstCompetingPrefs_succ.mpr ⟨hβL, hβ_comp⟩⟩)

private theorem firstCompetingNeSecond_left_inv (m : ℕ)
    (p : Fin (m + 2) × { β : Fin (m + 1) → Fin (m + 1) // β ∈ firstCompetingPrefs (m + 1) }) :
    firstCompetingNeSecondInv m (firstCompetingNeSecondTo m p) = p := by
  rcases p with ⟨a, ⟨β, hβ⟩⟩
  have h1 : (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2)) 1 = a :=
    Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) 1 a (a.succAbove ∘ β)
  refine Prod.ext h1 (Subtype.ext (funext fun i ↦ ?_))
  dsimp only [firstCompetingNeSecondInv, firstCompetingNeSecondTo]
  have h_at :
      (Fin.insertNth 1 a (a.succAbove ∘ β) : Fin (m + 2) → Fin (m + 2))
          ((1 : Fin (m + 2)).succAbove i) =
        a.succAbove (β i) :=
    Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 2)) 1 a (a.succAbove ∘ β) i
  exact finSuccAboveEquiv_symm_eq_of_eq h1 _ (β i) h_at

private theorem firstCompetingNeSecond_right_inv (m : ℕ)
    (p : { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 }) :
    firstCompetingNeSecondTo m (firstCompetingNeSecondInv m p) = p := by
  rcases p with ⟨α, hα, hne⟩
  apply Subtype.ext
  funext x
  dsimp only [firstCompetingNeSecondTo, firstCompetingNeSecondInv]
  refine Fin.succAboveCases 1 ?_ (fun i ↦ ?_) x
  · exact Fin.insertNth_apply_same (α := fun _ ↦ Fin (m + 2)) 1 (α 1) _
  · rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (m + 2)) 1 (α 1) _ i]
    have h := congrArg Subtype.val
      ((finSuccAboveEquiv (α 1)).apply_symm_apply
        ⟨α ((1 : Fin (m + 2)).succAbove i),
          firstCompetingNeSecond_ne_one ⟨α, hα, hne⟩ i⟩)
    rw [finSuccAboveEquiv_apply] at h
    exact h

/-- Bijection between `Fin (m + 2) × firstCompetingPrefs (m + 1)` and the subset of
`firstCompetingPrefs (m + 2)` with `α 0 ≠ α 1`, inserting car `1`'s preference `a` and shifting
the remaining preferences by `a.succAbove`. -/
def firstCompetingNeSecondEquiv (m : ℕ) :
    Fin (m + 2) × { β : Fin (m + 1) → Fin (m + 1) // β ∈ firstCompetingPrefs (m + 1) } ≃
      { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 } where
  toFun := firstCompetingNeSecondTo m
  invFun := firstCompetingNeSecondInv m
  left_inv := firstCompetingNeSecond_left_inv m
  right_inv := firstCompetingNeSecond_right_inv m

/-- The inverse of `firstCompetingNeSecondEquiv m` shifts each non-car-`1` preference via the
indicator subtraction by `1` whenever the preference exceeds `α 1`. -/
theorem val_firstCompetingNeSecondEquiv_symm_snd (m : ℕ)
    (α : { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 })
    (i : Fin (m + 1)) :
    (((firstCompetingNeSecondEquiv m).symm α).2.1 i : ℕ) =
      (α.1 ((1 : Fin (m + 2)).succAbove i) : ℕ) -
        if α.1 1 < α.1 ((1 : Fin (m + 2)).succAbove i) then 1 else 0 := by
  change (((finSuccAboveEquiv (α.1 1)).symm
    ⟨α.1 ((1 : Fin (m + 2)).succAbove i), _⟩ : Fin (m + 1)) : ℕ) = _
  exact val_finSuccAboveEquiv_symm (α.1 1) _

private theorem card_firstCompeting_ne_second_add_two (m : ℕ) :
    ((firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 ≠ α 1).card =
      (m + 2) * (firstCompetingPrefs (m + 1)).card := by
  let e :
      { α : Fin (m + 2) → Fin (m + 2) // α ∈ firstCompetingPrefs (m + 2) ∧ α 0 ≠ α 1 } ≃
        { α : Fin (m + 2) → Fin (m + 2) //
          α ∈ (firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 ≠ α 1 } :=
    { toFun := fun α ↦ ⟨α.1, Finset.mem_filter.mpr α.2⟩
      invFun := fun α ↦ ⟨α.1, Finset.mem_filter.mp α.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc := Fintype.card_congr ((firstCompetingNeSecondEquiv m).trans e)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe] at hc
  exact hc.symm

/-- Case `3 ≤ j ≤ n` (`α 0 ≠ α 1`):
`((firstCompetingPrefs n).filter fun α ↦ α 0 ≠ α 1).card = n * (firstCompetingPrefs (n - 1)).card`
for `n ≥ 2`. -/
theorem card_firstCompeting_ne_second {n : ℕ} (hn : 2 ≤ n) :
    ((firstCompetingPrefs n).filter fun α ↦
        α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ≠ α ⟨1, hn⟩).card =
      n * (firstCompetingPrefs (n - 1)).card := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h0 : (⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ : Fin (m + 2)) = 0 := Fin.ext rfl
  have h1 : (⟨1, hn⟩ : Fin (m + 2)) = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt hn])
  have hs : m + 2 - 1 = m + 1 := by omega
  have hfilt :
      ((firstCompetingPrefs (m + 2)).filter fun α ↦
          α ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ≠ α ⟨1, hn⟩) =
        (firstCompetingPrefs (m + 2)).filter fun α ↦ α 0 ≠ α 1 := by
    simp only [h0, h1]
  rw [hfilt, hs]
  exact card_firstCompeting_ne_second_add_two m

/-- Recurrence for `M_n`:
`(firstCompetingPrefs n).card = n * (firstCompetingPrefs (n - 1)).card + 2 * (n - 1)!`
for `n ≥ 2`. -/
theorem card_firstCompetingPrefs {n : ℕ} (hn : 2 ≤ n) :
    (firstCompetingPrefs n).card =
      n * (firstCompetingPrefs (n - 1)).card + 2 * (n - 1).factorial := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hpart := Finset.card_filter_add_card_filter_not (s := firstCompetingPrefs n)
    (p := fun α : Fin n → Fin n ↦ α i₀ = α i₁)
  have heq := card_firstCompeting_eq_second hn
  have hne := card_firstCompeting_ne_second hn
  dsimp only [i₀, i₁] at hpart
  simp_rw [← ne_eq] at hpart
  rw [heq, hne] at hpart
  exact hpart.symm.trans (add_comm _ _)

end EnumerateFirst

/-! ### Recurrences for `L_n` and Equality with Total Quicksort Comparisons -/

section MainTheorem

/-- First-order mixed recurrence for `nearlyLuckyCount n` when `n ≥ 2`:
`L_n = n * L_{n - 1} + n * |M_{n - 1}| + 2 * (n - 1)!`. -/
theorem nearlyLuckyCount_eq_add_firstCompeting {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n =
      n * nearlyLuckyCount (n - 1) + n * (firstCompetingPrefs (n - 1)).card +
        2 * (n - 1).factorial := by
  rw [nearlyLuckyCount_eq_add_competing n, card_nonFirstCompetingPrefs n,
    card_firstCompetingPrefs hn, add_assoc]

/-- The sequence `n ↦ (nearlyLuckyCount n : ℤ)` satisfies the second-order recurrence
`SatisfiesMainRecurrence`. -/
theorem satisfiesMainRecurrence_nearlyLuckyCount :
    SatisfiesMainRecurrence (fun n ↦ (nearlyLuckyCount n : ℤ)) := by
  refine ⟨by simp, by simp, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hrec := nearlyLuckyCount_eq_add_firstCompeting hn
  have hprev := nearlyLuckyCount_eq_add_competing (n - 1)
  rw [card_nonFirstCompetingPrefs (n - 1)] at hprev
  have hrecZ : (nearlyLuckyCount n : ℤ) =
      (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) +
        (n : ℤ) * ((firstCompetingPrefs (n - 1)).card : ℤ) +
        2 * ((n - 1).factorial : ℤ) := by
    exact_mod_cast hrec
  have hprevZ : (nearlyLuckyCount (n - 1) : ℤ) =
      ((n : ℤ) - 1) * (nearlyLuckyCount (n - 2) : ℤ) +
        ((firstCompetingPrefs (n - 1)).card : ℤ) := by
    have hs : n - 1 - 1 = n - 2 := by omega
    rw [hs] at hprev
    zify [hn1] at hprev
    exact hprev
  calc (nearlyLuckyCount n : ℤ)
      = (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) +
          (n : ℤ) * ((firstCompetingPrefs (n - 1)).card : ℤ) +
          2 * ((n - 1).factorial : ℤ) := hrecZ
    _ = 2 * (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) -
          (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) +
          (n : ℤ) * ((firstCompetingPrefs (n - 1)).card : ℤ) +
          2 * ((n - 1).factorial : ℤ) := by ring
    _ = 2 * (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) -
          (n : ℤ) * (((n : ℤ) - 1) * (nearlyLuckyCount (n - 2) : ℤ) +
            ((firstCompetingPrefs (n - 1)).card : ℤ)) +
          (n : ℤ) * ((firstCompetingPrefs (n - 1)).card : ℤ) +
          2 * ((n - 1).factorial : ℤ) := by rw [hprevZ]
    _ = 2 * (n : ℤ) * (nearlyLuckyCount (n - 1) : ℤ) -
          (n : ℤ) * ((n : ℤ) - 1) * (nearlyLuckyCount (n - 2) : ℤ) +
          2 * ((n - 1).factorial : ℤ) := by ring

/-- Natural-number form of the second-order recurrence for `nearlyLuckyCount n` when `n ≥ 2`. -/
theorem nearlyLuckyCount_secondOrder_nat {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n + n * (n - 1) * nearlyLuckyCount (n - 2) =
      2 * n * nearlyLuckyCount (n - 1) + 2 * (n - 1).factorial := by
  have hz := satisfiesMainRecurrence_nearlyLuckyCount.2.2 n hn
  zify [hn, (by omega : 1 ≤ n)]
  linarith

/-- For every `n : ℕ`, the number of preference lists with `n - 1` lucky cars equals the total
number of pivot comparisons made by `Quicksort` across all orderings of length `n`. -/
theorem nearlyLuckyCount_eq_quicksortTotalComparisons_all (n : ℕ) :
    nearlyLuckyCount n = quicksortTotalComparisons n := by
  have hfun := satisfiesMainRecurrence_unique
    satisfiesMainRecurrence_nearlyLuckyCount satisfiesMainRecurrence_quicksortTotalComparisons
  exact Int.ofNat.inj (congrFun hfun n)

/-- Main equality for `n ≥ 2`: `nearlyLuckyCount n = quicksortTotalComparisons n`. -/
theorem nearlyLuckyCount_eq_quicksortTotalComparisons {n : ℕ} (hn : 2 ≤ n) :
    nearlyLuckyCount n = quicksortTotalComparisons n := by
  have h1 := satisfiesMainRecurrence_nearlyLuckyCount.2.2 n hn
  have h2 := satisfiesMainRecurrence_quicksortTotalComparisons.2.2 n hn
  dsimp only at h1 h2
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons_all (n - 1),
    nearlyLuckyCount_eq_quicksortTotalComparisons_all (n - 2)] at h1
  exact Int.ofNat.inj (h1.trans h2.symm)

/-- Rational equality `L_n = n! Q_n` for `n ≥ 2`. -/
theorem nearlyLuckyCount_cast_eq_factorial_mul_expected {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyCount n : ℚ) = (n.factorial : ℚ) * quicksortExpectedComparisons n := by
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons hn,
    quicksortTotalComparisons_cast_eq_mul_expected]

/-- Closed-form harmonic formula `L_n = n! (2 (n + 1) H_n - 4n)` for `n ≥ 2`. -/
theorem nearlyLuckyCount_cast_eq_harmonic {n : ℕ} (hn : 2 ≤ n) :
    (nearlyLuckyCount n : ℚ) =
      (n.factorial : ℚ) * (2 * ((n : ℚ) + 1) * harmonic n - 4 * (n : ℚ)) := by
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons hn, quicksortTotalComparisons_cast_eq_harmonic]

/-- Concrete check at `n = 2`: `nearlyLuckyCount 2 = 2`. -/
theorem nearlyLuckyCount_two : nearlyLuckyCount 2 = 2 := by
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons (by decide), quicksortTotalComparisons_two]

/-- Concrete check at `n = 3`: `nearlyLuckyCount 3 = 16`. -/
theorem nearlyLuckyCount_three : nearlyLuckyCount 3 = 16 := by
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons (by decide), quicksortTotalComparisons_three]

/-- Concrete check at `n = 4`: `nearlyLuckyCount 4 = 116`. -/
theorem nearlyLuckyCount_four : nearlyLuckyCount 4 = 116 := by
  rw [nearlyLuckyCount_eq_quicksortTotalComparisons (by decide), quicksortTotalComparisons_four]

/-- Concrete check at `n = 2`: `(nonFirstCompetingPrefs 2).card = 0` and
`(firstCompetingPrefs 2).card = 2`. -/
theorem card_competing_two :
    (nonFirstCompetingPrefs 2).card = 0 ∧ (firstCompetingPrefs 2).card = 2 := by
  simp [card_nonFirstCompetingPrefs, card_firstCompetingPrefs (by decide : 2 ≤ 2)]

/-- Concrete check at `n = 3`: `(nonFirstCompetingPrefs 3).card = 6` and
`(firstCompetingPrefs 3).card = 10`. -/
theorem card_competing_three :
    (nonFirstCompetingPrefs 3).card = 6 ∧ (firstCompetingPrefs 3).card = 10 := by
  have hc2 := card_competing_two
  have hn3 := card_nonFirstCompetingPrefs 3
  have hf3 := card_firstCompetingPrefs (n := 3) (by decide)
  rw [nearlyLuckyCount_two] at hn3
  rw [hc2.2] at hf3
  norm_num at hn3 hf3
  exact ⟨hn3, hf3⟩

/-- Concrete check at `n = 4`: `(nonFirstCompetingPrefs 4).card = 64` and
`(firstCompetingPrefs 4).card = 52`. -/
theorem card_competing_four :
    (nonFirstCompetingPrefs 4).card = 64 ∧ (firstCompetingPrefs 4).card = 52 := by
  have hc3 := card_competing_three
  have hn4 := card_nonFirstCompetingPrefs 4
  have hf4 := card_firstCompetingPrefs (n := 4) (by decide)
  rw [nearlyLuckyCount_three] at hn4
  rw [hc3.2] at hf4
  norm_num at hn4 hf4
  exact ⟨hn4, hf4⟩

end MainTheorem

end Papers.arxiv_2306_13065
