module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v1),
   https://arxiv.org/abs/2312.00904v1, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.ContinuousDefs
public import Papers.arxiv_2312_00904.SequentialEquilibrium

import all Papers.arxiv_2312_00904.ContinuousDefs

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.PiSystem

/-!
# Continuous-State Kyle Game: Dyadic π-System and Discretisation Bridge

This file formalizes the dyadic `π`-system infrastructure on compact intervals `[a, b]` and the
Section 4.1 discretisation embedding bridge from Kühn and Lorenz, *Insider trading in discrete time
Kyle games* (`arXiv:2312.00904v1`):

- **Dyadic grid & `π`-system infrastructure**: `dyadicFloor_idempotent`,
  `dyadicFloor_eq_int_div_iff`, `dyadicFloor_mem_gridEX`, `dyadicPiSystem`,
  `isPiSystem_dyadicPiSystem`, and `generateFrom_dyadicPiSystem`.
- **Section 4.1 discretisation bridge**: `embedDiscStrategy`, `embedDiscPrice`,
  `projectDiscStrategy`, `discExpectedUtility_eq_discrete_expectedUtility` (Equation (4.4)),
  `discGame_optimality_embed`, `discGame_rationalPricing_embed` (Equation (4.5)), and
  `discGame_equilibrium_embed`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2312_00904

/-! ### 1. Dyadic floor identities and dyadic π-system on `[a, b]` -/

section DyadicPiSystem

open ContinuousKyleModel

lemma dyadicFloor_idempotent (n : ℕ) (y : ℝ) :
    dyadicFloor n (dyadicFloor n y) = dyadicFloor n y := by
  have h : dyadicFloor n y = (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n := by rfl
  rw [h, dyadicFloor_int_div]

lemma dyadicFloor_eq_int_div_iff {n : ℕ} {k : ℤ} {y : ℝ} :
    dyadicFloor n y = (k : ℝ) / (2 : ℝ) ^ n ↔
      (k : ℝ) / (2 : ℝ) ^ n ≤ y ∧ y < ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl : dyadicFloor n y = (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n := by rfl
  rw [hfl, div_left_inj₀ h2.ne', Int.cast_inj, Int.floor_eq_iff, div_le_iff₀ h2, lt_div_iff₀ h2]
  constructor
  · rintro ⟨h1, h2'⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2'⟩; exact ⟨by linarith, by linarith⟩

lemma dyadicFloor_mem_gridEX (M : ContinuousKyleModel) {n : ℕ} {x : ℝ} (hx : x ∈ M.EX) :
    dyadicFloor n x ∈ M.gridEX n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul1 : ((M.xLo * 2 ^ n : ℤ) : ℝ) ≤ (2 : ℝ) ^ n * x := by
    push_cast; rw [mul_comm (M.xLo : ℝ)]; exact mul_le_mul_of_nonneg_left hx.1 h2.le
  have hmul2 : (2 : ℝ) ^ n * x ≤ ((M.xHi * 2 ^ n : ℤ) : ℝ) := by
    push_cast; rw [mul_comm (M.xHi : ℝ)]; exact mul_le_mul_of_nonneg_left hx.2 h2.le
  exact M.mem_gridEX_iff.2 ⟨⌊(2 : ℝ) ^ n * x⌋,
    Int.le_floor.2 hmul1, Int.floor_le_iff.2 (hmul2.trans_lt (lt_add_one _)), by rfl⟩

/-- Dyadic `π`-system on `↥(Set.Icc (a : ℝ) (b : ℝ))` consisting of `∅`, half-open dyadic
intervals `[k / 2^m, l / 2^m)`, and right-closed tail intervals `[k / 2^m, b]`. -/
def dyadicPiSystem (a b : ℤ) : Set (Set ↥(Set.Icc (a : ℝ) (b : ℝ))) :=
  {∅} ∪
    { s | ∃ (m : ℕ) (k l : ℤ), a * (2 ^ m : ℤ) ≤ k ∧ k < l ∧ l ≤ b * (2 ^ m : ℤ) ∧
      s = Subtype.val ⁻¹' Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) } ∪
    { s | ∃ (m : ℕ) (k : ℤ), a * (2 ^ m : ℤ) ≤ k ∧ k ≤ b * (2 ^ m : ℤ) ∧
      s = Subtype.val ⁻¹' Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (b : ℝ) }

lemma dyadic_lift_eq (m n : ℕ) (hmn : m ≤ n) (k : ℤ) :
    (k : ℝ) / (2 : ℝ) ^ m = ((k * (2 ^ (n - m) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n := by
  have h2nm : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  push_cast; rw [hpow, mul_div_mul_right _ _ h2nm]

private lemma dyadic_lift_le {a k : ℤ} {m n : ℕ} (hmn : m ≤ n) (h : a * (2 ^ m : ℤ) ≤ k) :
    a * (2 ^ n : ℤ) ≤ k * (2 ^ (n - m) : ℤ) := by
  have hpow : (2 ^ n : ℤ) = (2 ^ m : ℤ) * (2 ^ (n - m) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma dyadic_lift_le' {b l : ℤ} {m n : ℕ} (hmn : m ≤ n) (h : l ≤ b * (2 ^ m : ℤ)) :
    l * (2 ^ (n - m) : ℤ) ≤ b * (2 ^ n : ℤ) := by
  have hpow : (2 ^ n : ℤ) = (2 ^ m : ℤ) * (2 ^ (n - m) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h (by positivity)

private lemma max_int_div_pow (m : ℕ) (p q : ℤ) :
    max ((p : ℝ) / (2 : ℝ) ^ m) ((q : ℝ) / (2 : ℝ) ^ m) = ((max p q : ℤ) : ℝ) / (2 : ℝ) ^ m := by
  rcases le_total p q with h | h
  · have h' : (p : ℝ) / (2 : ℝ) ^ m ≤ (q : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [max_eq_right h', max_eq_right h]
  · have h' : (q : ℝ) / (2 : ℝ) ^ m ≤ (p : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [max_eq_left h', max_eq_left h]

private lemma min_int_div_pow (m : ℕ) (p q : ℤ) :
    min ((p : ℝ) / (2 : ℝ) ^ m) ((q : ℝ) / (2 : ℝ) ^ m) = ((min p q : ℤ) : ℝ) / (2 : ℝ) ^ m := by
  rcases le_total p q with h | h
  · have h' : (p : ℝ) / (2 : ℝ) ^ m ≤ (q : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [min_eq_left h', min_eq_left h]
  · have h' : (q : ℝ) / (2 : ℝ) ^ m ≤ (p : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    rw [min_eq_right h', min_eq_right h]

private lemma dyadicPiSystem_ico_inter_icc {a b : ℤ} {m₁ m₂ : ℕ} {k₁ l₁ k₂ : ℤ}
    (ha₁ : a * (2 ^ m₁ : ℤ) ≤ k₁) (hb₁ : l₁ ≤ b * (2 ^ m₁ : ℤ)) :
    (Subtype.val ⁻¹' Set.Ico ((k₁ : ℝ) / (2 : ℝ) ^ m₁) ((l₁ : ℝ) / (2 : ℝ) ^ m₁) :
        Set ↥(Set.Icc (a : ℝ) (b : ℝ))) ∩
      Subtype.val ⁻¹' Set.Icc ((k₂ : ℝ) / (2 : ℝ) ^ m₂) (b : ℝ) ∈ dyadicPiSystem a b := by
  let m := max m₁ m₂
  have hm₁ : m₁ ≤ m := le_max_left _ _
  have hm₂ : m₂ ≤ m := le_max_right _ _
  let k₁' := k₁ * (2 ^ (m - m₁) : ℤ)
  let l₁' := l₁ * (2 ^ (m - m₁) : ℤ)
  let k₂' := k₂ * (2 ^ (m - m₂) : ℤ)
  have hl1b : (l₁' : ℝ) / (2 : ℝ) ^ m ≤ (b : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; exact_mod_cast dyadic_lift_le' hm₁ hb₁
  have hint :
      (Subtype.val ⁻¹' Set.Ico ((k₁ : ℝ) / (2 : ℝ) ^ m₁) ((l₁ : ℝ) / (2 : ℝ) ^ m₁) :
          Set ↥(Set.Icc (a : ℝ) (b : ℝ))) ∩
        Subtype.val ⁻¹' Set.Icc ((k₂ : ℝ) / (2 : ℝ) ^ m₂) (b : ℝ) =
      Subtype.val ⁻¹' Set.Ico ((max k₁' k₂' : ℤ) / (2 : ℝ) ^ m) ((l₁' : ℝ) / (2 : ℝ) ^ m) := by
    rw [dyadic_lift_eq m₁ m hm₁ k₁, dyadic_lift_eq m₁ m hm₁ l₁,
      dyadic_lift_eq m₂ m hm₂ k₂, ← Set.preimage_inter]
    congr 1; ext x
    simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc, ← max_int_div_pow, max_le_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ ↦ ⟨⟨h1, h3⟩, h2⟩,
      fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3, h2.le.trans hl1b⟩⟩
  rw [hint]
  by_cases hlt : max k₁' k₂' < l₁'
  · exact Or.inl (Or.inr ⟨m, max k₁' k₂', l₁',
      le_max_of_le_left (dyadic_lift_le hm₁ ha₁), hlt, dyadic_lift_le' hm₁ hb₁, rfl⟩)
  · have hle : ((l₁' : ℤ) : ℝ) / (2 : ℝ) ^ m ≤ ((max k₁' k₂' : ℤ) : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast not_lt.1 hlt) (by positivity)
    rw [Set.Ico_eq_empty hle.not_gt, Set.preimage_empty]; exact Or.inl (Or.inl rfl)

lemma isPiSystem_dyadicPiSystem (a b : ℤ) : IsPiSystem (dyadicPiSystem a b) := by
  intro s₁ hs₁ s₂ hs₂ _
  rcases hs₁ with (rfl | ⟨m₁, k₁, l₁, ha₁, _, hb₁, rfl⟩) | ⟨m₁, k₁, ha₁, hb₁, rfl⟩
  · simp [dyadicPiSystem]
  · rcases hs₂ with (rfl | ⟨m₂, k₂, l₂, ha₂, _, hb₂, rfl⟩) | ⟨m₂, k₂, _, _, rfl⟩
    · simp [dyadicPiSystem]
    · let m := max m₁ m₂
      have hm₁ : m₁ ≤ m := le_max_left _ _
      have hm₂ : m₂ ≤ m := le_max_right _ _
      let k₁' := k₁ * (2 ^ (m - m₁) : ℤ)
      let l₁' := l₁ * (2 ^ (m - m₁) : ℤ)
      let k₂' := k₂ * (2 ^ (m - m₂) : ℤ)
      let l₂' := l₂ * (2 ^ (m - m₂) : ℤ)
      have hint :
          (Subtype.val ⁻¹' Set.Ico ((k₁ : ℝ) / (2 : ℝ) ^ m₁) ((l₁ : ℝ) / (2 : ℝ) ^ m₁) :
              Set ↥(Set.Icc (a : ℝ) (b : ℝ))) ∩
            Subtype.val ⁻¹' Set.Ico ((k₂ : ℝ) / (2 : ℝ) ^ m₂) ((l₂ : ℝ) / (2 : ℝ) ^ m₂) =
          Subtype.val ⁻¹' Set.Ico ((max k₁' k₂' : ℤ) / (2 : ℝ) ^ m)
            ((min l₁' l₂' : ℤ) / (2 : ℝ) ^ m) := by
        rw [dyadic_lift_eq m₁ m hm₁ k₁, dyadic_lift_eq m₁ m hm₁ l₁,
          dyadic_lift_eq m₂ m hm₂ k₂, dyadic_lift_eq m₂ m hm₂ l₂,
          ← Set.preimage_inter, Set.Ico_inter_Ico, max_int_div_pow, min_int_div_pow]
      rw [hint]
      by_cases hlt : max k₁' k₂' < min l₁' l₂'
      · exact Or.inl (Or.inr ⟨m, max k₁' k₂', min l₁' l₂',
          le_max_of_le_left (dyadic_lift_le hm₁ ha₁), hlt,
          min_le_of_left_le (dyadic_lift_le' hm₁ hb₁), rfl⟩)
      · have hle : ((min l₁' l₂' : ℤ) : ℝ) / (2 : ℝ) ^ m ≤
            ((max k₁' k₂' : ℤ) : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast not_lt.1 hlt) (by positivity)
        rw [Set.Ico_eq_empty hle.not_gt, Set.preimage_empty]; exact Or.inl (Or.inl rfl)
    · exact dyadicPiSystem_ico_inter_icc ha₁ hb₁
  · rcases hs₂ with (rfl | ⟨m₂, k₂, l₂, ha₂, _, hb₂, rfl⟩) | ⟨m₂, k₂, ha₂, hb₂, rfl⟩
    · simp [dyadicPiSystem]
    · rw [Set.inter_comm]; exact dyadicPiSystem_ico_inter_icc ha₂ hb₂
    · let m := max m₁ m₂
      have hm₁ : m₁ ≤ m := le_max_left _ _
      have hm₂ : m₂ ≤ m := le_max_right _ _
      let k₁' := k₁ * (2 ^ (m - m₁) : ℤ)
      let k₂' := k₂ * (2 ^ (m - m₂) : ℤ)
      have hint :
          (Subtype.val ⁻¹' Set.Icc ((k₁ : ℝ) / (2 : ℝ) ^ m₁) (b : ℝ) :
              Set ↥(Set.Icc (a : ℝ) (b : ℝ))) ∩
            Subtype.val ⁻¹' Set.Icc ((k₂ : ℝ) / (2 : ℝ) ^ m₂) (b : ℝ) =
          Subtype.val ⁻¹' Set.Icc ((max k₁' k₂' : ℤ) / (2 : ℝ) ^ m) (b : ℝ) := by
        rw [dyadic_lift_eq m₁ m hm₁ k₁, dyadic_lift_eq m₂ m hm₂ k₂,
          ← Set.preimage_inter, Set.Icc_inter_Icc, min_self, max_int_div_pow]
      rw [hint]
      exact Or.inr ⟨m, max k₁' k₂', le_max_of_le_left (dyadic_lift_le hm₁ ha₁),
        max_le (dyadic_lift_le' hm₁ hb₁) (dyadic_lift_le' hm₂ hb₂), rfl⟩

lemma generateFrom_dyadicPiSystem {a b : ℤ} (hab : a < b) :
    (inferInstance : MeasurableSpace ↥(Set.Icc (a : ℝ) (b : ℝ))) =
      MeasurableSpace.generateFrom (dyadicPiSystem a b) := by
  refine le_antisymm ?_ ?_
  · change MeasurableSpace.comap Subtype.val inferInstance ≤ _
    rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iio_rat,
      MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨w, hw, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hw
    rcases hw with ⟨q, rfl⟩
    by_cases hqa : (q : ℝ) ≤ (a : ℝ)
    · have hemp : (Subtype.val ⁻¹' Set.Iio (q : ℝ) : Set ↥(Set.Icc (a : ℝ) (b : ℝ))) = ∅ := by
        ext ⟨x, hx⟩
        simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
        exact hqa.trans hx.1
      rw [hemp]; exact MeasurableSpace.measurableSet_generateFrom (Or.inl (Or.inl rfl))
    · have haq : (a : ℝ) < (q : ℝ) := lt_of_not_ge hqa
      by_cases hbq : (b : ℝ) < (q : ℝ)
      · have huniv : (Subtype.val ⁻¹' Set.Iio (q : ℝ) : Set ↥(Set.Icc (a : ℝ) (b : ℝ))) =
            Subtype.val ⁻¹' Set.Icc ((a : ℝ) / (2 : ℝ) ^ 0) (b : ℝ) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Icc, pow_zero, div_one]
          exact ⟨fun _ ↦ hx, fun _ ↦ hx.2.trans_lt hbq⟩
        rw [huniv]
        exact MeasurableSpace.measurableSet_generateFrom
          (Or.inr ⟨0, a, by simp, by simp [hab.le], rfl⟩)
      · have hqb : (q : ℝ) ≤ (b : ℝ) := le_of_not_gt hbq
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / ((q : ℝ) - (a : ℝ))) one_lt_two
        let l : ℕ → ℤ := fun n ↦ ⌈(2 : ℝ) ^ (n + N) * (q : ℝ)⌉ - 1
        have hl_lt : ∀ n : ℕ, ((l n : ℝ) / (2 : ℝ) ^ (n + N)) < (q : ℝ) := fun n ↦ by
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + N) := by positivity
          rw [div_lt_iff₀ h2, mul_comm]
          have hceil : ((⌈(2 : ℝ) ^ (n + N) * (q : ℝ)⌉ : ℤ) : ℝ) - 1 <
              (2 : ℝ) ^ (n + N) * (q : ℝ) := by
            linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ (n + N) * (q : ℝ))]
          simpa [l] using hceil
        have hl_ge : ∀ n : ℕ, (q : ℝ) - 1 / (2 : ℝ) ^ (n + N) ≤
            ((l n : ℝ) / (2 : ℝ) ^ (n + N)) := fun n ↦ by
          have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + N) := by positivity
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2]
          have hceil := Int.le_ceil ((2 : ℝ) ^ (n + N) * (q : ℝ))
          dsimp [l]; push_cast; linarith
        have ha_lt_l : ∀ n : ℕ, a * (2 ^ (n + N) : ℤ) < l n := fun n ↦ by
          have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (n + N) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_add_left N n)
          have hqsub : 0 < (q : ℝ) - (a : ℝ) := sub_pos.2 haq
          have h1' : 1 < ((q : ℝ) - (a : ℝ)) * (2 : ℝ) ^ N := by
            rwa [div_lt_iff₀ hqsub, mul_comm] at hN
          have h1 : 1 / ((2 : ℝ) ^ (n + N)) < (q : ℝ) - (a : ℝ) := by
            rw [div_lt_iff₀ (by positivity)]
            exact h1'.trans_le (mul_le_mul_of_nonneg_left h2N hqsub.le)
          have h2 : (a : ℝ) < (l n : ℝ) / (2 : ℝ) ^ (n + N) := by linarith [hl_ge n]
          have h3 : (a : ℝ) * (2 : ℝ) ^ (n + N) < (l n : ℝ) := by
            rwa [lt_div_iff₀ (by positivity)] at h2
          exact_mod_cast h3
        have hl_le_b : ∀ n : ℕ, l n ≤ b * (2 ^ (n + N) : ℤ) := fun n ↦ by
          have h1 : (l n : ℝ) / (2 : ℝ) ^ (n + N) < (b : ℝ) := (hl_lt n).trans_le hqb
          rw [div_lt_iff₀ (by positivity)] at h1; exact_mod_cast h1.le
        have huni : (Subtype.val ⁻¹' Set.Iio (q : ℝ) : Set ↥(Set.Icc (a : ℝ) (b : ℝ))) =
            ⋃ n : ℕ, Subtype.val ⁻¹' Set.Ico
              (((a * (2 ^ (n + N) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (n + N))
              ((l n : ℝ) / (2 : ℝ) ^ (n + N)) := by
          ext ⟨x, hx⟩
          simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_Ico]
          constructor
          · intro hxq
            obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / ((q : ℝ) - x)) one_lt_two
            refine ⟨n, ?_, ?_⟩
            · have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + N) := by positivity
              push_cast; rw [mul_div_cancel_right₀ _ h2.ne']; exact hx.1
            · have h2N : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + N) :=
                pow_le_pow_right₀ (by norm_num) (Nat.le_add_right n N)
              have hqx : 0 < (q : ℝ) - x := sub_pos.2 hxq
              have h1 : 1 < ((q : ℝ) - x) * (2 : ℝ) ^ n := by
                rwa [div_lt_iff₀ hqx, mul_comm] at hn
              have h2 : 1 / (2 : ℝ) ^ (n + N) < (q : ℝ) - x := by
                rw [div_lt_iff₀ (by positivity)]
                exact h1.trans_le (mul_le_mul_of_nonneg_left h2N hqx.le)
              linarith [hl_ge n]
          · rintro ⟨n, _, hxl⟩; exact hxl.trans (hl_lt n)
        rw [huni]
        exact MeasurableSet.iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
          (Or.inl (Or.inr ⟨n + N, a * (2 ^ (n + N) : ℤ), l n, le_rfl, ha_lt_l n,
            hl_le_b n, rfl⟩))
  · refine MeasurableSpace.generateFrom_le ?_
    rintro s ((rfl | ⟨m, k, l, _, _, _, rfl⟩) | ⟨m, k, _, _, rfl⟩)
    · exact MeasurableSet.empty
    · exact measurableSet_Ico.preimage measurable_subtype_coe
    · exact measurableSet_Icc.preimage measurable_subtype_coe

end DyadicPiSystem

/-! ### 2. Discretisation embedding bridge (Section 4.1) -/

section DiscretisationBridge

open ContinuousKyleModel

private lemma measure_compl_posCellGrid_union {μ : Measure ℝ}
    {E : Set ℝ} {G : Finset ℝ} (n : ℕ) (hsupp : μ Eᶜ = 0)
    (hmap : ∀ x ∈ E, dyadicFloor n x ∈ G) :
    μ (⋃ x ∈ G.filter (fun c ↦ 0 < μ (E ∩ dyadicFloor n ⁻¹' {c})),
      E ∩ dyadicFloor n ⁻¹' {x})ᶜ = 0 := by
  classical
  let P := G.filter (fun c ↦ 0 < μ (E ∩ dyadicFloor n ⁻¹' {c}))
  let U := ⋃ x ∈ P, E ∩ dyadicFloor n ⁻¹' {x}
  have hsub_compl : Uᶜ ⊆ Eᶜ ∪ (E \ U) := fun x hx ↦
    if hxE : x ∈ E then Or.inr ⟨hxE, hx⟩ else Or.inl hxE
  have hdiff_null : μ (E \ U) = 0 := by
    refine le_antisymm ?_ bot_le
    let Z := G.filter (fun c ↦ μ (E ∩ dyadicFloor n ⁻¹' {c}) = 0)
    have hcov : E \ U ⊆ ⋃ x ∈ Z, E ∩ dyadicFloor n ⁻¹' {x} := by
      intro x ⟨hxE, hxU⟩
      have hgx := hmap x hxE
      refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hgx, ?_⟩) ⟨hxE, rfl⟩
      by_contra hne
      exact hxU (Set.mem_biUnion (Finset.mem_filter.2 ⟨hgx, pos_iff_ne_zero.2 hne⟩) ⟨hxE, rfl⟩)
    calc
      μ (E \ U) ≤ μ (⋃ x ∈ Z, E ∩ dyadicFloor n ⁻¹' {x}) := measure_mono hcov
      _ ≤ ∑ x ∈ Z, μ (E ∩ dyadicFloor n ⁻¹' {x}) := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun x hx ↦ (Finset.mem_filter.1 hx).2
  exact le_antisymm ((measure_mono hsub_compl).trans
    ((measure_union_le _ _).trans (by simp [hsupp, hdiff_null]))) bot_le

lemma measurableSet_dyadicCell (n : ℕ) (S₀ : Set ℝ) (hS₀ : MeasurableSet S₀) (a : ℝ) :
    MeasurableSet (S₀ ∩ dyadicFloor n ⁻¹' {a}) :=
  hS₀.inter ((measurable_dyadicFloor n) (measurableSet_singleton a))

lemma pairwiseDisjoint_dyadicCell (n : ℕ) (S₀ : Set ℝ) :
    (Set.univ : Set ℝ).PairwiseDisjoint (fun a ↦ S₀ ∩ dyadicFloor n ⁻¹' {a}) :=
  fun _ _ _ _ hab ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ hab (h1.2.symm.trans h2.2)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

lemma integral_finset_sum_smul_dirac {α : Type*} (s : Finset α)
    (w : α → ℝ) (hw : ∀ a ∈ s, 0 ≤ w a) (p : α → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ a ∈ s, ENNReal.ofReal (w a) • Measure.dirac (p a)) =
      ∑ a ∈ s, w a * f (p a) := by
  have hint : ∀ a ∈ s, Integrable f (ENNReal.ofReal (w a) • Measure.dirac (p a)) := fun a _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_ofReal (hw a ha)]

lemma integral_eq_finset_sum_of_null_compl {μ : Measure ℝ} [IsFiniteMeasure μ]
    (s : Finset ℝ) (hsupp : μ (↑s)ᶜ = 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂μ = ∑ x ∈ s, (μ {x}).toReal * f x := by
  have hsing : ∀ x ∈ s, IntegrableOn f {x} μ := fun x _ ↦
    (integrableOn_const (C := f x) (measure_ne_top μ {x})).congr_fun
      (fun y hy ↦ by simp [Set.mem_singleton_iff.1 hy]) (measurableSet_singleton x)
  have hbi : (↑s : Set ℝ) = ⋃ x ∈ s, ({x} : Set ℝ) := by ext; simp
  have hint_s : IntegrableOn f (↑s) μ := by
    rw [hbi]; exact integrableOn_finset_iUnion.2 fun x hx ↦ hsing x hx
  have hint_compl : IntegrableOn f (↑s)ᶜ μ := by
    rw [IntegrableOn, Measure.restrict_eq_zero.2 hsupp]; exact integrable_zero_measure
  have hint : Integrable f μ := integrableOn_univ.1
    (by rw [← Set.union_compl_self (↑s : Set ℝ)]; exact hint_s.union hint_compl)
  rw [← integral_add_compl s.measurableSet hint,
    show ∫ x in (↑s : Set ℝ)ᶜ, f x ∂μ = 0 by
      rw [Measure.restrict_eq_zero.2 hsupp, integral_zero_measure],
    add_zero, hbi, integral_biUnion_finset s (fun x _ ↦ measurableSet_singleton x)
    (fun _ _ _ _ hab ↦ Set.disjoint_singleton.2 hab) (fun x hx ↦ hsing x hx)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul]

lemma integral_partition_const {μ : Measure ℝ} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (C : ι → Set ℝ)
    (hCm : ∀ i ∈ s, MeasurableSet (C i))
    (hCdisj : (s : Set ι).PairwiseDisjoint C)
    (hnull : μ (⋃ i ∈ s, C i)ᶜ = 0)
    (f : ℝ → ℝ) (g : ι → ℝ)
    (hfg : ∀ i ∈ s, ∀ x ∈ C i, f x = g i) :
    ∫ x, f x ∂μ = ∑ i ∈ s, μ.real (C i) * g i := by
  let h : ℝ → ℝ := fun x ↦ ∑ i ∈ s, (C i).indicator (fun _ ↦ g i) x
  have hae : f =ᵐ[μ] h := by
    filter_upwards [compl_mem_ae_iff.2 hnull] with x hx
    simp only [Set.mem_compl_iff, not_not, Set.mem_iUnion, exists_prop] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    have hsum : h x = g i := by
      dsimp [h]
      rw [Finset.sum_eq_single i (fun j hj hji ↦
        Set.indicator_of_notMem (Set.disjoint_left.1 (hCdisj hi hj hji.symm) hxi) _)
        (fun hni ↦ absurd hi hni), Set.indicator_of_mem hxi]
    rw [hsum, hfg i hi x hxi]
  rw [integral_congr_ae hae, integral_finsetSum s fun i hi ↦
    (integrable_indicator_iff (hCm i hi)).2 (integrableOn_const (measure_ne_top μ (C i)))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_indicator (hCm i hi), setIntegral_const, smul_eq_mul]

namespace ContinuousKyleModel

variable (M : ContinuousKyleModel)

/-- Canonical insider node in `M.discGame n` for state `i : Fin (M.discGame n).N`. -/
def txNodeOfState (n : ℕ) (i : Fin (M.discGame n).N) : DiscreteKyleGame.TXNode (M.discGame n) where
  t := ⟨0, (M.discGame n).T_pos⟩
  hist := finZeroElim
  chain := DiscreteKyleGame.InfoChain.ofState (M.discGame n) 1 i

/-- Unique state index `i : Fin (M.discGame n).N` realized at a node `τ : TXNode (M.discGame n)`. -/
def txNodeState (n : ℕ) (τ : DiscreteKyleGame.TXNode (M.discGame n)) :
    Fin (M.discGame n).N :=
  (τ.chain.last_nonempty (Nat.succ_pos τ.t.1)).choose

lemma txNode_eq_txNodeOfState (n : ℕ) (τ : DiscreteKyleGame.TXNode (M.discGame n)) :
    τ = M.txNodeOfState n (M.txNodeState n τ) := by
  have hT : (M.discGame n).T = 1 := M.discGame_T n
  rcases τ with ⟨t, hist, chain⟩
  have ht : t = ⟨0, (M.discGame n).T_pos⟩ := Fin.ext (by have := t.2; omega)
  subst ht
  have hchain : chain = DiscreteKyleGame.InfoChain.ofState (M.discGame n) 1
      (M.txNodeState n ⟨⟨0, (M.discGame n).T_pos⟩, hist, chain⟩) :=
    chain.eq_ofState_of_mem (Nat.succ_pos 0)
      (chain.last_nonempty (Nat.succ_pos 0)).choose_spec
  ext
  · rfl
  · exact heq_of_eq (funext fun k ↦ Fin.elim0 k)
  · exact heq_of_eq hchain

@[simp]
lemma txNodeState_txNodeOfState (n : ℕ) (i : Fin (M.discGame n).N) :
    M.txNodeState n (M.txNodeOfState n i) = i := by
  have hmem := ((M.txNodeOfState n i).chain.last_nonempty (Nat.succ_pos 0)).choose_spec
  have hpart0 : (M.discGame n).partAt 0 = ⊥ := by
    rw [(M.discGame n).partAt_lt (M.discGame n).T_pos, M.discGame_infoPart]
  have hbot : (⊥ : Finpartition (Finset.univ : Finset (Fin (M.discGame n).N))).part i = {i} :=
    Finpartition.part_eq_of_mem ⊥ (Finpartition.mem_bot_iff.2 ⟨i, Finset.mem_univ i, rfl⟩)
      (Finset.mem_singleton_self i)
  have hcell : (DiscreteKyleGame.InfoChain.ofState (M.discGame n) 1 i).cell 0 = {i} := by
    rw [DiscreteKyleGame.InfoChain.ofState_cell, Fin.val_zero, hpart0, hbot]
  exact Finset.mem_singleton.1
    (Eq.mp (congrArg (fun S ↦ M.txNodeState n (M.txNodeOfState n i) ∈ S) hcell) hmem)

/-- State index `i : Fin (M.discGame n).N` corresponding to a positive-mass grid point
`v ∈ M.discValuesGrid n`. -/
def discValueIndex (n : ℕ) {v : ℝ} (hv : v ∈ M.discValuesGrid n) :
    Fin (M.discGame n).N :=
  ((M.discValuesOrderIso n).symm ⟨v, hv⟩).rev.cast (M.discGame_N n).symm

@[simp]
lemma discGame_v_discValueIndex (n : ℕ) {v : ℝ} (hv : v ∈ M.discValuesGrid n) :
    (M.discGame n).v (M.discValueIndex n hv) = v := by
  have hidx : (M.discValueIndex n hv).cast (M.discGame_N n) =
      ((M.discValuesOrderIso n).symm ⟨v, hv⟩).rev := Fin.ext rfl
  rw [M.discGame_v_apply, hidx, Fin.rev_rev, OrderIso.apply_symm_apply]

@[simp]
lemma discValueIndex_discGame_v (n : ℕ) (i : Fin (M.discGame n).N)
    (hv : (M.discGame n).v i ∈ M.discValuesGrid n) :
    M.discValueIndex n hv = i := by
  apply Fin.ext
  have h : (M.discValuesOrderIso n (i.cast (M.discGame_N n)).rev : ℝ) = (M.discGame n).v i :=
    (M.discGame_v_apply n i).symm
  have hsub : (⟨(M.discGame n).v i, hv⟩ : ↥(M.discValuesGrid n)) =
      M.discValuesOrderIso n (i.cast (M.discGame_N n)).rev := Subtype.ext h.symm
  simp only [discValueIndex, hsub, OrderIso.symm_apply_apply, Fin.rev_rev, Fin.val_cast]

lemma discGame_v_mem_discValuesGrid (n : ℕ) (i : Fin (M.discGame n).N) :
    (M.discGame n).v i ∈ M.discValuesGrid n := by
  rw [M.discGame_v_apply]; exact (M.discValuesOrderIso n (i.cast (M.discGame_N n)).rev).2

lemma discGame_v_mem_contEV (n : ℕ) (i : Fin (M.discGame n).N) :
    (M.discGame n).v i ∈ contEV :=
  gridEV_subset_contEV n (Finset.mem_filter.1 (M.discGame_v_mem_discValuesGrid n i)).1

lemma discGame_v_injective (n : ℕ) : Function.Injective (M.discGame n).v := by
  intro i j hij
  rw [M.discGame_v_apply, M.discGame_v_apply] at hij
  have hij'' := (M.discValuesOrderIso n).injective (Subtype.ext hij)
  have hrev := congrArg Fin.rev hij''
  simp only [Fin.rev_rev] at hrev
  exact Fin.ext (by simpa using congrArg Fin.val hrev)

private lemma dyadicFloor_discGame_v (n : ℕ) (i : Fin (M.discGame n).N) :
    dyadicFloor n ((M.discGame n).v i) = (M.discGame n).v i := by
  have hgv := (Finset.mem_filter.1 (M.discGame_v_mem_discValuesGrid n i)).1
  rcases Finset.mem_image.1 hgv with ⟨k, _, hk⟩
  rw [← hk]; exact dyadicFloor_int_div n k

private lemma integral_nu_partition_discGame (n : ℕ) (f : ℝ → ℝ) (g : Fin (M.discGame n).N → ℝ)
    (hfg : ∀ i : Fin (M.discGame n).N,
      ∀ v ∈ contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}, f v = g i) :
    ∫ v, f v ∂M.nu = ∑ i : Fin (M.discGame n).N, (M.discGame n).nu i * g i := by
  let CV : Fin (M.discGame n).N → Set ℝ := fun i ↦ contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}
  have hCVm : ∀ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)), MeasurableSet (CV i) :=
    fun _ _ ↦ measurableSet_dyadicCell n contEV measurableSet_Icc _
  have hCVdisj : ((Finset.univ : Finset (Fin (M.discGame n).N)) :
      Set (Fin (M.discGame n).N)).PairwiseDisjoint CV :=
    fun _ _ _ _ hij ↦ pairwiseDisjoint_dyadicCell n contEV (Set.mem_univ _) (Set.mem_univ _)
      (fun heq ↦ hij (M.discGame_v_injective n heq))
  have hnullV : M.nu (⋃ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)), CV i)ᶜ = 0 := by
    have hU : (⋃ i ∈ (Finset.univ : Finset (Fin (M.discGame n).N)), CV i) =
        ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v} := by
      ext v
      simp only [Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop, CV]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, M.discGame_v_mem_discValuesGrid n i, hi⟩,
        fun ⟨_, hv', hmem⟩ ↦ ⟨M.discValueIndex n hv', by rwa [M.discGame_v_discValueIndex]⟩⟩
    rw [hU]
    exact measure_compl_posCellGrid_union n M.nu_support fun _ hv ↦ dyadicFloor_mem_gridEV hv
  rw [integral_partition_const Finset.univ CV hCVm hCVdisj hnullV _ _ (fun i _ ↦ hfg i)]
  dsimp only [CV]
  simp_rw [← M.discGame_nu_apply n]

private lemma integral_zeta_partition_discGame (n : ℕ) (f : ℝ → ℝ) (g : ↥(M.discGame n).EZ → ℝ)
    (hfg : ∀ z : ↥(M.discGame n).EZ, ∀ r ∈ contEZ ∩ dyadicFloor n ⁻¹' {(z : ℝ)}, f r = g z) :
    ∫ r, f r ∂M.zeta = ∑ z : ↥(M.discGame n).EZ, (M.discGame n).zeta z * g z := by
  let CZ : ↥(M.discGame n).EZ → Set ℝ := fun z ↦ contEZ ∩ dyadicFloor n ⁻¹' {(z : ℝ)}
  have hCZm : ∀ z ∈ (Finset.univ : Finset ↥(M.discGame n).EZ), MeasurableSet (CZ z) :=
    fun _ _ ↦ measurableSet_dyadicCell n contEZ measurableSet_Icc _
  have hCZdisj : ((Finset.univ : Finset ↥(M.discGame n).EZ) :
      Set ↥(M.discGame n).EZ).PairwiseDisjoint CZ :=
    fun _ _ _ _ hne ↦ pairwiseDisjoint_dyadicCell n contEZ (Set.mem_univ _) (Set.mem_univ _)
      (fun heq ↦ hne (Subtype.ext heq))
  have hnullZ : M.zeta (⋃ z ∈ (Finset.univ : Finset ↥(M.discGame n).EZ), CZ z)ᶜ = 0 := by
    have hU : (⋃ z ∈ (Finset.univ : Finset ↥(M.discGame n).EZ), CZ z) =
        ⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z} := by
      ext z; simp only [CZ, Set.mem_iUnion, Finset.mem_univ, true_and, exists_prop]
      exact ⟨fun ⟨z', hz'⟩ ↦ ⟨(z' : ℝ), z'.2, hz'⟩, fun ⟨z', hz', hm⟩ ↦ ⟨⟨z', hz'⟩, hm⟩⟩
    rw [hU]
    exact measure_compl_posCellGrid_union n M.zeta_support fun _ hz ↦ dyadicFloor_mem_gridEZ hz
  rw [integral_partition_const Finset.univ CZ hCZm hCZdisj hnullZ _ _ (fun z _ ↦ hfg z)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [M.discGame_zeta_apply n z]

/-- Piecewise-constant embedding of a discrete strategy `ξ_d` in `M.discGame n` into
`M.XiDisc n`. -/
def embedDiscStrategy (n : ℕ)
    (ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)) (v : ℝ) : Measure ℝ :=
  if hv : dyadicFloor n v ∈ M.discValuesGrid n then
    ∑ x : ↥(M.discGame n).EX,
      ENNReal.ofReal (ξ_d (M.txNodeOfState n (M.discValueIndex n hv)) x) •
        Measure.dirac (x : ℝ)
  else Measure.dirac 0

/-- Piecewise-constant embedding of a discrete price function `S_d` in `M.discGame n` into
`M.PriceDisc n`. -/
def embedDiscPrice (n : ℕ)
    (S_d : DiscreteKyleGame.PricingSpace (M.discGame n)) (y : ℝ) : ℝ :=
  if hy : dyadicFloor n y ∈ (M.discGame n).EY then
    S_d ⟨0, (M.discGame n).T_pos⟩ (fun _ ↦ ⟨dyadicFloor n y, hy⟩)
  else 0

/-- Projection of an embedded continuous strategy `ξ ∈ M.XiDisc n` back onto `M.discGame n`. -/
def projectDiscStrategy (n : ℕ) (ξ : ℝ → Measure ℝ) :
    DiscreteKyleGame.BehaviourStrategySpace (M.discGame n) :=
  fun τ x ↦ (ξ ((M.discGame n).v (M.txNodeState n τ)) {(x : ℝ)}).toReal

lemma embedDiscStrategy_apply_discGame_v (n : ℕ)
    (ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)) (i : Fin (M.discGame n).N) :
    M.embedDiscStrategy n ξ_d ((M.discGame n).v i) =
      ∑ x : ↥(M.discGame n).EX,
        ENNReal.ofReal (ξ_d (M.txNodeOfState n i) x) • Measure.dirac (x : ℝ) := by
  have hfl : dyadicFloor n ((M.discGame n).v i) = (M.discGame n).v i :=
    M.dyadicFloor_discGame_v n i
  have hfl_mem : dyadicFloor n ((M.discGame n).v i) ∈ M.discValuesGrid n := by
    rw [hfl]; exact M.discGame_v_mem_discValuesGrid n i
  dsimp [embedDiscStrategy]
  simp only [hfl_mem, ↓reduceDIte]
  have hidx : M.discValueIndex n hfl_mem = i := by
    apply M.discGame_v_injective; rw [M.discGame_v_discValueIndex, hfl]
  rw [hidx]

lemma embedDiscStrategy_mem_XiDisc (n : ℕ)
    {ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)}
    (hξ : ξ_d ∈ DiscreteKyleGame.Xi (M.discGame n)) :
    M.embedDiscStrategy n ξ_d ∈ M.XiDisc n := by
  classical
  have hprob : ∀ v : ℝ, IsProbabilityMeasure (M.embedDiscStrategy n ξ_d v) := fun v ↦ by
    dsimp [embedDiscStrategy]
    split_ifs with hv
    · refine ⟨?_⟩
      have hsim := (DiscreteKyleGame.mem_Xi_iff_forall.1 hξ)
        (M.txNodeOfState n (M.discValueIndex n hv))
      rw [measure_finset_sum_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, mul_one,
        ← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hsim.1 x]
      rw [← Finset.univ_eq_attach, hsim.2, ENNReal.ofReal_one]
    · infer_instance
  have hmeas : ∀ s : Set ℝ, MeasurableSet s →
      Measurable (fun v ↦ M.embedDiscStrategy n ξ_d v s) := fun s hs ↦ by
    have hfl := measurable_dyadicFloor n
    have h_eq : (fun v ↦ M.embedDiscStrategy n ξ_d v s) = fun v ↦
        if dyadicFloor n v ∈ (M.discValuesGrid n : Set ℝ) then
          ∑ i : Fin (M.discGame n).N,
            if dyadicFloor n v = (M.discGame n).v i then
              ∑ x : ↥(M.discGame n).EX,
                ENNReal.ofReal (ξ_d (M.txNodeOfState n i) x) * (if (x : ℝ) ∈ s then 1 else 0)
            else 0
        else if (0 : ℝ) ∈ s then 1 else 0 := by
      ext v; dsimp [embedDiscStrategy]
      by_cases hv : dyadicFloor n v ∈ M.discValuesGrid n
      · simp only [hv, ↓reduceDIte, Finset.mem_coe, ↓reduceIte]
        rw [measure_finset_sum_apply]
        have hidx_eq : ∀ i : Fin (M.discGame n).N,
            dyadicFloor n v = (M.discGame n).v i ↔ i = M.discValueIndex n hv := fun i ↦
          ⟨fun heq ↦ M.discGame_v_injective n (by rw [M.discGame_v_discValueIndex, heq]),
            fun heq ↦ by subst heq; rw [M.discGame_v_discValueIndex]⟩
        simp only [hidx_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_apply,
          smul_eq_mul, Measure.dirac_apply' _ hs, Set.indicator, Pi.one_apply]
      · simp only [hv, ↓reduceDIte, Finset.mem_coe, ↓reduceIte, Measure.dirac_apply' _ hs,
          Set.indicator, Pi.one_apply]
    rw [h_eq]
    refine Measurable.ite (hfl (M.discValuesGrid n).measurableSet) ?_ measurable_const
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      Measurable.ite (hfl (measurableSet_singleton _)) measurable_const measurable_const
  have hsupp_EX : ∀ v : ℝ, M.embedDiscStrategy n ξ_d v M.EXᶜ = 0 := fun v ↦ by
    dsimp [embedDiscStrategy]
    split_ifs with hv
    · rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : (x : ℝ) ∈ M.EX :=
        M.gridEX_subset_EX n (by rw [← M.discGame_EX n]; exact x.2)
      simp [Measure.dirac_apply' _ M.measurableSet_EX.compl, hx]
    · simp [Measure.dirac_apply' _ M.measurableSet_EX.compl, M.zero_mem_EX]
  refine ⟨⟨⟨hprob, hmeas⟩, hsupp_EX⟩, fun v _ ↦ ?_, fun v _ ↦ ?_⟩
  · dsimp [embedDiscStrategy]; rw [dyadicFloor_idempotent]
  · dsimp [embedDiscStrategy]
    split_ifs with hv
    · rw [measure_finset_sum_apply]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hx : (x : ℝ) ∈ (M.gridEX n : Set ℝ) := by rw [← M.discGame_EX n]; exact x.2
      simp [Measure.dirac_apply' _ (M.measurableSet_EX.diff (M.gridEX n).measurableSet), hx]
    · simp [Measure.dirac_apply' _ (M.measurableSet_EX.diff (M.gridEX n).measurableSet),
        M.zero_mem_gridEX n]

lemma embedDiscPrice_mem_PriceDisc (n : ℕ)
    {S_d : DiscreteKyleGame.PricingSpace (M.discGame n)}
    (hS : S_d ∈ DiscreteKyleGame.PricingSet (M.discGame n)) :
    M.embedDiscPrice n S_d ∈ M.PriceDisc n := by
  classical
  have hmeas : Measurable (M.embedDiscPrice n S_d) := by
    have hfl := measurable_dyadicFloor n
    have h_eq : M.embedDiscPrice n S_d = fun y ↦
        if dyadicFloor n y ∈ ((M.discGame n).EY : Set ℝ) then
          ∑ y' : ↥(M.discGame n).EY,
            if dyadicFloor n y = (y' : ℝ) then
              S_d ⟨0, (M.discGame n).T_pos⟩ (fun _ ↦ y')
            else 0
        else 0 := by
      ext y; dsimp [embedDiscPrice]
      by_cases hy : dyadicFloor n y ∈ (M.discGame n).EY
      · simp only [hy, dite_true, Finset.mem_coe, ite_true]
        have h_eq' : ∀ y' : ↥(M.discGame n).EY,
            (dyadicFloor n y = (y' : ℝ)) ↔ y' = ⟨dyadicFloor n y, hy⟩ := fun y' ↦ by
          rw [Subtype.ext_iff, eq_comm]
        simp [h_eq']
      · simp [hy]
    rw [h_eq]
    refine Measurable.ite (hfl ((M.discGame n).EY).measurableSet) ?_ measurable_const
    exact Finset.measurable_sum Finset.univ fun _ _ ↦
      Measurable.ite (hfl (measurableSet_singleton _)) measurable_const measurable_const
  have hbd : ∀ y : ℝ, M.embedDiscPrice n S_d y ∈ contEV := fun y ↦ by
    dsimp [embedDiscPrice]
    split_ifs with hy
    · have hSbd := (DiscreteKyleGame.mem_PricingSet_iff.1 hS) ⟨0, (M.discGame n).T_pos⟩
        (fun _ ↦ ⟨dyadicFloor n y, hy⟩)
      rw [DiscreteKyleGame.vMin_def, DiscreteKyleGame.vMax_def] at hSbd
      have hvMin := M.discGame_v_mem_contEV n ⟨(M.discGame n).N - 1,
        Nat.sub_lt (M.discGame n).N_pos zero_lt_one⟩
      have hvMax := M.discGame_v_mem_contEV n ⟨0, (M.discGame n).N_pos⟩
      exact ⟨hvMin.1.trans hSbd.1, hSbd.2.trans hvMax.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨hmeas, hbd⟩, fun y _ ↦ ?_⟩
  simp [embedDiscPrice, dyadicFloor_idempotent]

private lemma xiDisc_apply_compl_discGame_EX {n : ℕ} {ξ : ℝ → Measure ℝ}
    (hξ : ξ ∈ M.XiDisc n) {v : ℝ} (hv : v ∈ contEV) :
    ξ v (↑(M.discGame n).EX)ᶜ = 0 := by
  classical
  rw [M.discGame_EX n]
  refine le_antisymm ?_ bot_le
  have hsub : (↑(M.gridEX n) : Set ℝ)ᶜ ⊆ M.EXᶜ ∪ (M.EX \ ↑(M.gridEX n)) := fun x hx ↦
    if hxE : x ∈ M.EX then Or.inr ⟨hxE, hx⟩ else Or.inl hxE
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by simp [hξ.1.2 v, hξ.2.2 v hv]))

lemma projectDiscStrategy_mem_Xi (n : ℕ) {ξ : ℝ → Measure ℝ} (hξ : ξ ∈ M.XiDisc n) :
    M.projectDiscStrategy n ξ ∈ DiscreteKyleGame.Xi (M.discGame n) := by
  refine DiscreteKyleGame.mem_Xi_iff_forall.2 fun τ ↦ ⟨fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  let v₀ : ℝ := (M.discGame n).v (M.txNodeState n τ)
  have hprob : IsProbabilityMeasure (ξ v₀) := hξ.1.1.1 v₀
  have hsupp := M.xiDisc_apply_compl_discGame_EX hξ (M.discGame_v_mem_contEV n (M.txNodeState n τ))
  have hsum_eq : ∑ x : ↥(M.discGame n).EX, ξ v₀ {(x : ℝ)} =
      ξ v₀ ↑(M.discGame n).EX := by
    rw [Finset.sum_coe_sort (M.discGame n).EX (fun x ↦ ξ v₀ {x}),
      ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.2 hab)
        (fun x _ ↦ measurableSet_singleton x),
      show (⋃ b ∈ (M.discGame n).EX, ({b} : Set ℝ)) = ↑(M.discGame n).EX by ext; simp]
  have huniv : ξ v₀ ↑(M.discGame n).EX = 1 := by
    rw [← add_zero (ξ v₀ ↑(M.discGame n).EX), ← hsupp,
      ← measure_union disjoint_compl_right (M.discGame n).EX.measurableSet.compl,
      Set.union_compl_self, measure_univ]
  dsimp [projectDiscStrategy]
  change (∑ x : ↥(M.discGame n).EX, (ξ v₀ {(x : ℝ)}).toReal) = 1
  rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top (ξ v₀) _), hsum_eq, huniv, ENNReal.toReal_one]

lemma projectDiscStrategy_embedDiscStrategy (n : ℕ)
    {ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)}
    (hξ : ξ_d ∈ DiscreteKyleGame.Xi (M.discGame n)) :
    M.projectDiscStrategy n (M.embedDiscStrategy n ξ_d) = ξ_d := by
  ext τ x
  dsimp [projectDiscStrategy]
  rw [M.embedDiscStrategy_apply_discGame_v n ξ_d (M.txNodeState n τ), measure_finset_sum_apply]
  have hsing : ∀ y : ↥(M.discGame n).EX,
      (ENNReal.ofReal (ξ_d (M.txNodeOfState n (M.txNodeState n τ)) y) •
        Measure.dirac (y : ℝ)) {(x : ℝ)} =
      if y = x then ENNReal.ofReal (ξ_d (M.txNodeOfState n (M.txNodeState n τ)) x) else 0 :=
    fun y ↦ by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
  simp only [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← M.txNode_eq_txNodeOfState n τ]
  exact ENNReal.toReal_ofReal (((DiscreteKyleGame.mem_Xi_iff_forall.1 hξ) τ).1 x)

private lemma txNodeAt_zero_discGame (n : ℕ) (i : Fin (M.discGame n).N)
    (hist : Fin (M.discGame n).T → ↥(M.discGame n).EX × ↥(M.discGame n).EZ) :
    (DiscreteKyleGame.Omega.ofStateHist (M.discGame n) i hist).txNodeAt
        ⟨0, (M.discGame n).T_pos⟩ = M.txNodeOfState n i := by
  rw [DiscreteKyleGame.Omega.txNodeAt_eq]
  dsimp [txNodeOfState]
  congr 1
  · exact funext fun k ↦ Fin.elim0 k
  · refine DiscreteKyleGame.InfoChain.ext (funext fun s ↦ ?_)
    rw [DiscreteKyleGame.InfoChain.take_cell, DiscreteKyleGame.Omega.chain_ofStateHist,
      DiscreteKyleGame.InfoChain.ofState_cell, DiscreteKyleGame.InfoChain.ofState_cell]

private def discGameHistEquiv (n : ℕ) :
    (Fin (M.discGame n).T → ↥(M.discGame n).EX × ↥(M.discGame n).EZ) ≃
      ↥(M.discGame n).EX × ↥(M.discGame n).EZ where
  toFun f := f ⟨0, (M.discGame n).T_pos⟩
  invFun p _ := p
  left_inv f := funext fun s ↦ congrArg f (Fin.ext (by
    have hT := M.discGame_T n; have := s.2; omega))
  right_inv _ := rfl

lemma discExpectedUtility_eq_discrete_expectedUtility (n : ℕ)
    {ξ : ℝ → Measure ℝ} (hξ : ξ ∈ M.XiDisc n)
    {S_d : DiscreteKyleGame.PricingSpace (M.discGame n)}
    (_hS : S_d ∈ DiscreteKyleGame.PricingSet (M.discGame n)) :
    M.discExpectedUtility n ξ (M.embedDiscPrice n S_d) =
      (M.discGame n).expectedUtility (M.projectDiscStrategy n ξ) S_d := by
  let G := M.discGame n
  let S := M.embedDiscPrice n S_d
  have hz_eval : ∀ (i : Fin G.N) (x : ↥G.EX),
      (∫ z : ℝ, (x : ℝ) * (dyadicFloor n (G.v i) - S ((x : ℝ) + z)) ∂M.zeta) =
        ∑ z : ↥G.EZ, G.zeta z *
          ((G.v i - S_d ⟨0, G.T_pos⟩ (fun _ ↦ G.addEY x z)) * (x : ℝ)) := by
    intro i x
    rcases M.mem_gridEX_iff.1 (by rw [← M.discGame_EX n]; exact x.2) with ⟨kx, _, _, hkx⟩
    refine M.integral_zeta_partition_discGame n _ _ fun z r hr ↦ ?_
    have hfl_add : dyadicFloor n ((x : ℝ) + r) = (x : ℝ) + (z : ℝ) := by
      rw [← hkx, dyadicFloor_int_div_add, hkx, hr.2]
    have hmem_add : dyadicFloor n ((x : ℝ) + r) ∈ G.EY := by
      rw [hfl_add, ← G.coe_addEY x z]; exact (G.addEY x z).2
    have hS_eq : S ((x : ℝ) + r) = S_d ⟨0, G.T_pos⟩ (fun _ ↦ G.addEY x z) := by
      dsimp [S, embedDiscPrice]
      split_ifs with hy
      · congr 1; funext _; exact Subtype.ext (hfl_add.trans (G.coe_addEY x z).symm)
      · exact absurd hmem_add hy
    rw [M.dyadicFloor_discGame_v n i, hS_eq]; ring
  have hx_eval : ∀ (i : Fin G.N) (v : ℝ),
      v ∈ contEV ∩ dyadicFloor n ⁻¹' {G.v i} →
      (∫ x : ℝ, (∫ z : ℝ, x * (dyadicFloor n v - S (x + z)) ∂M.zeta) ∂(ξ v)) =
        ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
          M.projectDiscStrategy n ξ (M.txNodeOfState n i) x * G.zeta z *
            ((G.v i - S_d ⟨0, G.T_pos⟩ (fun _ ↦ G.addEY x z)) * (x : ℝ)) := by
    intro i v hv
    have hξv_eq : ξ v = ξ (G.v i) := by
      have h1 := hξ.2.1 v hv.1
      rwa [show dyadicFloor n v = G.v i from hv.2] at h1
    have hprob : IsProbabilityMeasure (ξ (G.v i)) := hξ.1.1.1 (G.v i)
    have hsupp := M.xiDisc_apply_compl_discGame_EX hξ (M.discGame_v_mem_contEV n i)
    rw [hξv_eq, integral_eq_finset_sum_of_null_compl G.EX hsupp,
      ← Finset.sum_coe_sort G.EX (fun x ↦ (ξ (G.v i) {x}).toReal * _)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfl_v : dyadicFloor n v = dyadicFloor n (G.v i) := by
      rw [show dyadicFloor n v = G.v i from hv.2, M.dyadicFloor_discGame_v n i]
    rw [hfl_v, hz_eval i x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hp_eq : (ξ (G.v i) {(x : ℝ)}).toReal =
        M.projectDiscStrategy n ξ (M.txNodeOfState n i) x := by
      dsimp [projectDiscStrategy]; rw [M.txNodeState_txNodeOfState]
    rw [hp_eq]; ring
  rw [M.discExpectedUtility_def, M.integral_nu_partition_discGame n _ _ hx_eval]
  simp_rw [Finset.mul_sum]
  symm
  rw [G.expectedUtility_def]
  let e : DiscreteKyleGame.Omega G ≃ Fin G.N × (↥G.EX × ↥G.EZ) :=
    G.omegaEquivStateHist.trans (Equiv.prodCongr (Equiv.refl _) (M.discGameHistEquiv n))
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, e, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  let hist : Fin G.T → ↥G.EX × ↥G.EZ := fun _ ↦ (x, z)
  let ω := DiscreteKyleGame.Omega.ofStateHist G i hist
  have hω_eq : G.omegaEquivStateHist.symm (i, (M.discGameHistEquiv n).symm (x, z)) = ω :=
    DiscreteKyleGame.omegaEquivStateHist_symm_apply G (i, hist)
  rw [hω_eq, G.realisationProb_def, G.payoff_def]
  have hT : G.T = 1 := M.discGame_T n
  have huniq : (Finset.univ : Finset (Fin G.T)) = {⟨0, G.T_pos⟩} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; have := s.2; omega
  rw [huniq, Finset.prod_singleton, Finset.sum_singleton]
  have hpref : ω.orderFlowPrefix ⟨0, G.T_pos⟩ = fun _ ↦ G.addEY x z := by
    ext s; rw [DiscreteKyleGame.Omega.orderFlowPrefix_apply]; simp [ω, hist]
  have htx : ω.txNodeAt ⟨0, G.T_pos⟩ = M.txNodeOfState n i :=
    M.txNodeAt_zero_discGame n i hist
  simp only [htx, ω, DiscreteKyleGame.Omega.state_ofStateHist,
    DiscreteKyleGame.Omega.hist_ofStateHist, hist, hpref]
  ring

lemma discGame_optimality_embed (n : ℕ)
    {ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)}
    {S_d : DiscreteKyleGame.PricingSpace (M.discGame n)}
    (heq : (M.discGame n).IsKyleEquilibrium ξ_d S_d)
    (ξ₀ : ℝ → Measure ℝ) (hξ₀ : ξ₀ ∈ M.XiDisc n) :
    M.discExpectedUtility n ξ₀ (M.embedDiscPrice n S_d) ≤
      M.discExpectedUtility n (M.embedDiscStrategy n ξ_d) (M.embedDiscPrice n S_d) := by
  rcases (DiscreteKyleGame.isKyleEquilibrium_iff.1 heq) with ⟨hξ_d, hS_d, hopt, _⟩
  rw [M.discExpectedUtility_eq_discrete_expectedUtility n hξ₀ hS_d,
    M.discExpectedUtility_eq_discrete_expectedUtility n
      (M.embedDiscStrategy_mem_XiDisc n hξ_d) hS_d,
    M.projectDiscStrategy_embedDiscStrategy n hξ_d]
  exact hopt (M.projectDiscStrategy n ξ₀) (M.projectDiscStrategy_mem_Xi n hξ₀)

private lemma eval_embedDisc_indicator_eq (n : ℕ)
    {ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)}
    (hξ_d : ξ_d ∈ DiscreteKyleGame.Xi (M.discGame n))
    (A : Set ℝ) (y₀ : ℝ) (hA_iff : ∀ y : ℝ, dyadicFloor n y = y₀ ↔ y ∈ A)
    (F : ℝ → ℝ → ℝ) (F_d : Fin (M.discGame n).N → ℝ)
    (hF : ∀ (i : Fin (M.discGame n).N) (v : ℝ) (x : ↥(M.discGame n).EX)
      (z : ↥(M.discGame n).EZ) (r : ℝ),
      v ∈ contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i} →
      r ∈ contEZ ∩ dyadicFloor n ⁻¹' {(z : ℝ)} → (x : ℝ) + r ∈ A → F v ((x : ℝ) + r) = F_d i) :
    (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator (F v) (x + z) ∂M.zeta)
      ∂(M.embedDiscStrategy n ξ_d v)) ∂M.nu) =
      ∑ i : Fin (M.discGame n).N, ∑ x : ↥(M.discGame n).EX, ∑ z : ↥(M.discGame n).EZ,
        if (x : ℝ) + (z : ℝ) = y₀ then
          (M.discGame n).nu i * (ξ_d (M.txNodeOfState n i) x * (M.discGame n).zeta z) * F_d i
        else 0 := by
  let G := M.discGame n
  let ξ := M.embedDiscStrategy n ξ_d
  have hξ_mem := M.embedDiscStrategy_mem_XiDisc n hξ_d
  have hv_step : ∀ (i : Fin G.N) (v : ℝ),
      v ∈ contEV ∩ dyadicFloor n ⁻¹' {G.v i} →
      (∫ x : ℝ, (∫ z : ℝ, A.indicator (F v) (x + z) ∂M.zeta) ∂(ξ v)) =
        ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
          if (x : ℝ) + (z : ℝ) = y₀ then ξ_d (M.txNodeOfState n i) x * G.zeta z * F_d i
          else 0 := by
    intro i v hv
    have hξv_eq : ξ v = ξ (G.v i) := by
      have h1 := hξ_mem.2.1 v hv.1
      rwa [show dyadicFloor n v = G.v i from hv.2] at h1
    rw [hξv_eq]
    change (∫ x : ℝ, (∫ z : ℝ, A.indicator (F v) (x + z) ∂M.zeta)
      ∂(M.embedDiscStrategy n ξ_d (G.v i))) = _
    rw [M.embedDiscStrategy_apply_discGame_v n ξ_d i, integral_finset_sum_smul_dirac Finset.univ
      (fun x ↦ ξ_d (M.txNodeOfState n i) x)
      (fun x _ ↦ ((DiscreteKyleGame.mem_Xi_iff_forall.1 hξ_d) _).1 x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases M.mem_gridEX_iff.1 (by rw [← M.discGame_EX n]; exact x.2) with ⟨kx, _, _, hkx⟩
    rw [M.integral_zeta_partition_discGame n _ (fun z ↦
        if (x : ℝ) + (z : ℝ) = y₀ then F_d i else 0) (fun z r hr ↦ by
      have hfl_add : dyadicFloor n ((x : ℝ) + r) = (x : ℝ) + (z : ℝ) := by
        rw [← hkx, dyadicFloor_int_div_add, hkx, hr.2]
      have hmem_iff : (x : ℝ) + r ∈ A ↔ (x : ℝ) + (z : ℝ) = y₀ := by rw [← hA_iff, hfl_add]
      by_cases hA : (x : ℝ) + r ∈ A
      · rw [Set.indicator_of_mem hA, ite_eq_left_iff.2 (fun h ↦ absurd (hmem_iff.1 hA) h),
          hF i v x z r hv hr hA]
      · rw [Set.indicator_of_notMem hA, ite_eq_right_iff.2 (fun h ↦ absurd (hmem_iff.2 h) hA)])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> ring
  rw [M.integral_nu_partition_discGame n _ _ hv_step]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> ring

private lemma joint_marginal_singlePeriod (n : ℕ)
    (ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n))
    (y_d : Fin 1 → ↥(M.discGame n).EY) (y₀ : ℝ) (hy₀ : (y_d 0 : ℝ) = y₀) :
    ∀ i : Fin (M.discGame n).N,
      (M.discGame n).orderFlowJointProb ξ_d ⟨0, (M.discGame n).T_pos⟩ i y_d =
        ∑ x : ↥(M.discGame n).EX, ∑ z : ↥(M.discGame n).EZ,
          if (x : ℝ) + (z : ℝ) = y₀ then
            (M.discGame n).nu i * (ξ_d (M.txNodeOfState n i) x * (M.discGame n).zeta z)
          else 0 := by
  let G := M.discGame n
  intro i
  rw [G.orderFlowJointProb_def]
  let e : DiscreteKyleGame.Omega G ≃ Fin G.N × (↥G.EX × ↥G.EZ) :=
    G.omegaEquivStateHist.trans (Equiv.prodCongr (Equiv.refl _) (M.discGameHistEquiv n))
  rw [Finset.sum_filter, ← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, e, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.refl_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    let hist : Fin G.T → ↥G.EX × ↥G.EZ := fun _ ↦ (x, z)
    let ω := DiscreteKyleGame.Omega.ofStateHist G i hist
    have hω_eq : G.omegaEquivStateHist.symm (i, (M.discGameHistEquiv n).symm (x, z)) = ω :=
      DiscreteKyleGame.omegaEquivStateHist_symm_apply G (i, hist)
    simp only [hω_eq]
    have hstate : ω.state = i := DiscreteKyleGame.Omega.state_ofStateHist G i hist
    have hpref_iff : ω.orderFlowPrefix ⟨0, G.T_pos⟩ = y_d ↔ (x : ℝ) + (z : ℝ) = y₀ := by
      constructor
      · intro h
        have hs := congrFun h 0
        rw [DiscreteKyleGame.Omega.orderFlowPrefix_apply] at hs
        simpa [ω, hist, hy₀] using congrArg Subtype.val hs
      · intro h; ext s
        have hs0 : s = 0 := Fin.ext (by have := s.2; simp only [Fin.val_zero] at *; omega)
        subst hs0
        rw [DiscreteKyleGame.Omega.orderFlowPrefix_apply]
        simpa [ω, hist, hy₀] using h
    have hprob : G.realisationProb ξ_d ω =
        G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) := by
      rw [G.realisationProb_def, hstate]
      have hT : G.T = 1 := M.discGame_T n
      have huniq : (Finset.univ : Finset (Fin G.T)) = {⟨0, G.T_pos⟩} := by
        ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext; have := s.2; omega
      rw [huniq, Finset.prod_singleton]
      have htx : ω.txNodeAt ⟨0, G.T_pos⟩ = M.txNodeOfState n i :=
        M.txNodeAt_zero_discGame n i hist
      rw [htx]
      simp [ω, hist]
    rw [hprob]
    by_cases hxz : (x : ℝ) + (z : ℝ) = y₀
    · have hcond : ω.state = i ∧ ω.orderFlowPrefix ⟨0, G.T_pos⟩ = y_d :=
        ⟨hstate, hpref_iff.2 hxz⟩
      simp only [hcond, hxz, and_self, ↓reduceIte]
      rfl
    · have hcond : ¬(ω.state = i ∧ ω.orderFlowPrefix ⟨0, G.T_pos⟩ = y_d) :=
        fun h ↦ hxz (hpref_iff.1 h.2)
      simp only [hcond, hxz, ↓reduceIte]
  · intro j _ hji
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
    simp only [DiscreteKyleGame.omegaEquivStateHist_symm_apply,
      DiscreteKyleGame.Omega.state_ofStateHist, hji, false_and, ↓reduceIte]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma discGame_rationalPricing_embed (n : ℕ)
    {ξ_d : DiscreteKyleGame.BehaviourStrategySpace (M.discGame n)}
    {S_d : DiscreteKyleGame.PricingSpace (M.discGame n)}
    (heq : (M.discGame n).IsKyleEquilibrium ξ_d S_d) :
    M.IsDiscRationalPricing n (M.embedDiscStrategy n ξ_d) (M.embedDiscPrice n S_d) := by
  rcases (DiscreteKyleGame.isKyleEquilibrium_iff.1 heq) with ⟨hξ_d, _, _, hrat⟩
  rcases (DiscreteKyleGame.isRationalPricing_iff.1 hrat) with ⟨_, hrat_eq⟩
  let G := M.discGame n
  let S := M.embedDiscPrice n S_d
  intro k _ _
  let A : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)
  let y₀ : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  have hA_iff : ∀ y : ℝ, dyadicFloor n y = y₀ ↔ y ∈ A := fun _ ↦ dyadicFloor_eq_int_div_iff
  have hRHS_eq := M.eval_embedDisc_indicator_eq n hξ_d A y₀ hA_iff
    (fun v _ ↦ dyadicFloor n v) G.v (fun _ _ _ _ _ hv _ _ ↦ hv.2)
  change (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator S (x + z) ∂M.zeta)
    ∂(M.embedDiscStrategy n ξ_d v)) ∂M.nu) = _
  rw [hRHS_eq]
  by_cases hy₀ : y₀ ∈ G.EY
  · let y_d : Fin 1 → ↥G.EY := fun _ ↦ ⟨y₀, hy₀⟩
    have hLHS_eq := M.eval_embedDisc_indicator_eq n hξ_d A y₀ hA_iff
      (fun _ y ↦ S y) (fun _ ↦ S_d ⟨0, G.T_pos⟩ y_d)
      (fun _ _ x z r _ _ hA ↦ by
        have hfl_A : dyadicFloor n ((x : ℝ) + r) = y₀ := (hA_iff _).2 hA
        dsimp [S, embedDiscPrice]
        split_ifs with hy
        · congr 1; funext _; exact Subtype.ext hfl_A
        · exact absurd (by rwa [hfl_A]) hy)
    rw [hLHS_eq]
    have hjoint := M.joint_marginal_singlePeriod n ξ_d y_d y₀ rfl
    have hmarg : G.orderFlowMarginalProb ξ_d ⟨0, G.T_pos⟩ y_d =
        ∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
          if (x : ℝ) + (z : ℝ) = y₀ then
            G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z)
          else 0 := by
      rw [G.orderFlowMarginalProb_def]; exact Finset.sum_congr rfl fun i _ ↦ hjoint i
    by_cases hpos : 0 < G.orderFlowMarginalProb ξ_d ⟨0, G.T_pos⟩ y_d
    · have hS_eq : S_d ⟨0, G.T_pos⟩ y_d =
          ∑ i : Fin G.N, G.condBeliefProb ξ_d ⟨0, G.T_pos⟩ i y_d * G.v i :=
        hrat_eq ⟨0, G.T_pos⟩ y_d hpos
      have hmul : S_d ⟨0, G.T_pos⟩ y_d * G.orderFlowMarginalProb ξ_d ⟨0, G.T_pos⟩ y_d =
          ∑ i : Fin G.N, G.orderFlowJointProb ξ_d ⟨0, G.T_pos⟩ i y_d * G.v i := by
        rw [hS_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [G.condBeliefProb_def, div_mul_eq_mul_div, div_mul_cancel₀ _ hpos.ne']
      calc
        (∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
            if (x : ℝ) + (z : ℝ) = y₀ then
              G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) * S_d ⟨0, G.T_pos⟩ y_d
            else 0)
            = S_d ⟨0, G.T_pos⟩ y_d * G.orderFlowMarginalProb ξ_d ⟨0, G.T_pos⟩ y_d := by
              rw [hmarg, Finset.mul_sum]; simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦
                Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
        _ = ∑ i : Fin G.N, G.orderFlowJointProb ξ_d ⟨0, G.T_pos⟩ i y_d * G.v i := hmul
        _ = ∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
              if (x : ℝ) + (z : ℝ) = y₀ then
                G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) * G.v i
              else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hjoint i, Finset.sum_mul]; simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ by
                split_ifs <;> ring
    · have hnn : ∀ (i : Fin G.N) (x : ↥G.EX) (z : ↥G.EZ),
          0 ≤ if (x : ℝ) + (z : ℝ) = y₀ then
            G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) else 0 := fun i x z ↦ by
        split_ifs
        · exact mul_nonneg (G.nu_pos _).le (mul_nonneg
            (((DiscreteKyleGame.mem_Xi_iff_forall.1 hξ_d) _).1 _) (G.zeta_pos _).le)
        · exact le_rfl
      have hzero : (∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
          if (x : ℝ) + (z : ℝ) = y₀ then
            G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) else 0) = 0 := by
        rw [← hmarg]
        exact le_antisymm (not_lt.1 hpos) (by
          rw [hmarg]; exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦
            Finset.sum_nonneg fun z _ ↦ hnn i x z)
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun x _ ↦
          Finset.sum_nonneg fun z _ ↦ hnn i x z] at hzero
      have hterm0 : ∀ i : Fin G.N, ∀ x : ↥G.EX, ∀ z : ↥G.EZ, (x : ℝ) + (z : ℝ) = y₀ →
          G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) = 0 := fun i x z hxz ↦ by
        have hx0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x' _ ↦
          Finset.sum_nonneg fun z' _ ↦ hnn i x' z')).1 (hzero i (Finset.mem_univ i)) x
          (Finset.mem_univ x)
        have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun z' _ ↦ hnn i x z')).1 hx0 z
          (Finset.mem_univ z)
        rwa [ite_eq_left_iff.2 (fun h ↦ absurd hxz h)] at hz0
      have h0_eq : ∀ (F_d : Fin G.N → ℝ),
          (∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
            if (x : ℝ) + (z : ℝ) = y₀ then
              G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) * F_d i
            else 0) = 0 := fun _ ↦
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun x _ ↦
          Finset.sum_eq_zero fun z _ ↦ by
            split_ifs with hxz
            · rw [hterm0 i x z hxz, zero_mul]
            · rfl
      rw [h0_eq, h0_eq]
  · have hno : ∀ (x : ↥G.EX) (z : ↥G.EZ), (x : ℝ) + (z : ℝ) ≠ y₀ := fun x z hxz ↦
      hy₀ (by rw [← hxz, ← G.coe_addEY x z]; exact (G.addEY x z).2)
    have hLHS_eq := M.eval_embedDisc_indicator_eq n hξ_d A y₀ hA_iff
      (fun _ y ↦ S y) (fun _ ↦ 0) (fun _ _ x z r _ hr hA ↦ by
        rcases M.mem_gridEX_iff.1 (by rw [← M.discGame_EX n]; exact x.2) with ⟨kx, _, _, hkx⟩
        have hfl : dyadicFloor n ((x : ℝ) + r) = (x : ℝ) + (z : ℝ) := by
          rw [← hkx, dyadicFloor_int_div_add, hkx, hr.2]
        exact absurd (hfl.symm.trans ((hA_iff _).2 hA)) (hno x z))
    rw [hLHS_eq]
    have h0_eq : ∀ (F_d : Fin G.N → ℝ),
        (∑ i : Fin G.N, ∑ x : ↥G.EX, ∑ z : ↥G.EZ,
          if (x : ℝ) + (z : ℝ) = y₀ then
            G.nu i * (ξ_d (M.txNodeOfState n i) x * G.zeta z) * F_d i
          else 0) = 0 := fun _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun x _ ↦
        Finset.sum_eq_zero fun z _ ↦ by rw [ite_eq_right_iff.2 (fun h ↦ absurd h (hno x z))]
    rw [h0_eq, h0_eq]

/-- **Discretisation equilibrium embedding** (Section 4.1): every `M.discGame n` equilibrium
embeds into `(ξⁿ, Sⁿ) ∈ M.XiDisc n × M.PriceDisc n` satisfying discrete optimality and
rational pricing (Equations (4.4)–(4.5)). -/
theorem discGame_equilibrium_embed (n : ℕ) :
    ∃ (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ),
      ξ ∈ M.XiDisc n ∧ S ∈ M.PriceDisc n ∧
      (∀ ξ₀ ∈ M.XiDisc n, M.discExpectedUtility n ξ₀ S ≤ M.discExpectedUtility n ξ S) ∧
      M.IsDiscRationalPricing n ξ S := by
  obtain ⟨ξ_d, S_d, heq⟩ := (M.discGame n).theorem_discrete_trade
  rcases (DiscreteKyleGame.isKyleEquilibrium_iff.1 heq) with ⟨hξ_d, hS_d, _, _⟩
  exact ⟨M.embedDiscStrategy n ξ_d, M.embedDiscPrice n S_d,
    M.embedDiscStrategy_mem_XiDisc n hξ_d, M.embedDiscPrice_mem_PriceDisc n hS_d,
    M.discGame_optimality_embed n heq, M.discGame_rationalPricing_embed n heq⟩

end ContinuousKyleModel

end DiscretisationBridge

end Papers.arxiv_2312_00904
