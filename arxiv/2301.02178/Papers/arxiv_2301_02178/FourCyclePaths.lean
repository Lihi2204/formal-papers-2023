/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Fernau, Kshitij Gajjar, "Sum
   labelling graphs of maximum degree two", arXiv:2301.02178, https://arxiv.org/abs/2301.02178,
   DOI: https://doi.org/10.1016/j.disc.2024.113893. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02178.FourCycleRigidity
public import Papers.arxiv_2301_02178.PathExtensions

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Sum Labellings of `C₄ + P_k` (`k ≥ 3`) and `C₄ + 2P₂` (`arXiv:2301.02178`)

This module formalizes the remaining `4`-cycle-plus-path sum-number constructions in Section 5.1
of Henning Fernau and Kshitij Gajjar, *Sum Labelling Graphs of Maximum Degree Two*
(`arXiv:2301.02178`), proved under standard Lean axioms:

- **Fibonacci-tail `C₄ + P_k` scheme (`c4PathSeq`, `c4PathLabel`) and unlabelled Lemma 13**:
  labels `C₄` by `(1, 3, 9, 11)` and `P_k` (`k ≥ 3`) by `(12, 4, 16, 20, 36, ...)` with single
  isolate `c4PathSeq k`, proving `isSumLabeling_c4PathLabel` and
  `(cycleGraph 4 ⊕g pathGraph k).sumNumber = 1` for all `k ≥ 3`
  (`sumNumber_cycleGraph_four_sum_pathGraph`).
- **Concrete small-range witnesses for `k = 3, 4, 5`**: verifies `(1, 3, 9, 11; 12, 4, 16; 20)`
  (`isSumLabeling_c4_p3_witness`), `(1, 2, 6, 11; 17, 3, 8, 12; 20)`
  (`isSumLabeling_c4_p4_small_witness`), and `(2, 5, 8, 11; 26, 13, 7, 19, 20; 39)`
  (`isSumLabeling_c4_p5_small_witness`).
- **Lemma 14: `σ(C₄ + 2P₂) = 1`**: applies Proposition 3
  (`sumNumber_sum_pathGraph_of_sumNumber_eq_two`) to the repaired `2`-isolate sum labelling
  `(1, 7, 13, 19; 20, 32; 8, 52)` of `C₄ + P₂`
  (`sumNumber_cycleGraph_four_sum_two_pathGraph_two`).

## Main declarations

- `Papers.arxiv_2301_02178.c4PathSeq`, `Papers.arxiv_2301_02178.c4PathLabel`,
  `Papers.arxiv_2301_02178.isSumLabeling_c4PathLabel`.
- `Papers.arxiv_2301_02178.sumNumber_cycleGraph_four_sum_pathGraph`.
- `Papers.arxiv_2301_02178.isSumLabeling_c4_p3_witness`,
  `Papers.arxiv_2301_02178.isSumLabeling_c4_p4_small_witness`,
  `Papers.arxiv_2301_02178.isSumLabeling_c4_p5_small_witness`.
- `Papers.arxiv_2301_02178.sumNumber_cycleGraph_four_sum_two_pathGraph_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.02178`):
- Unlabelled Lemma 13 and small-range remarks (Section 5.1, lines 1778–1795): `c4PathSeq`,
  `c4PathLabel`, `isSumLabeling_c4PathLabel`, `sumNumber_cycleGraph_four_sum_pathGraph`,
  `isSumLabeling_c4_p3_witness`, `isSumLabeling_c4_p4_small_witness`,
  `isSumLabeling_c4_p5_small_witness`.
-  (Lemma 14, Section 5.1, lines 1798–1804):
  `sumNumber_cycleGraph_four_sum_two_pathGraph_two`.

## Formalization Notes

None.
-/

public section

open SimpleGraph PaperLib.SimpleGraph
open scoped Finset

namespace Papers.arxiv_2301_02178

/-! ### 1. General `C₄ + P_k` (`k ≥ 3`) Fibonacci-Tail Construction -/

section C4PlusLongPath

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, hn⟩ => absurd hn (by omega)

/-- Path label sequence `12, 4, 16, 20, 36, 56, ...` used to label `cycleGraph 4 ⊕g pathGraph k`
(`k ≥ 3`) with a single isolated vertex when paired with `(1, 3, 9, 11)` on `cycleGraph 4`. -/
@[expose]
def c4PathSeq : ℕ → ℕ
  | 0 => 12
  | 1 => 4
  | i + 2 => sumFib 16 20 i

@[simp]
theorem c4PathSeq_zero : c4PathSeq 0 = 12 := rfl

@[simp]
theorem c4PathSeq_one : c4PathSeq 1 = 4 := rfl

@[simp]
theorem c4PathSeq_add_two (i : ℕ) : c4PathSeq (i + 2) = sumFib 16 20 i := rfl

/-- Explicit `1`-isolate vertex labelling of `(cycleGraph 4 ⊕g pathGraph k) ⊕g ⊥₁` (`k ≥ 3`)
assigning `(1, 3, 9, 11)` to `cycleGraph 4`, `c4PathSeq` to `pathGraph k`, and `c4PathSeq k` to
the isolated vertex. -/
@[expose]
def c4PathLabel (k : ℕ) : (Fin 4 ⊕ Fin k) ⊕ Fin 1 → ℕ :=
  Sum.elim (Sum.elim ![1, 3, 9, 11] (fun i : Fin k ↦ c4PathSeq i.val)) (fun _ ↦ c4PathSeq k)

@[simp]
theorem c4PathLabel_inl_inl (k : ℕ) (u : Fin 4) :
    c4PathLabel k (.inl (.inl u)) = ![1, 3, 9, 11] u := rfl

@[simp]
theorem c4PathLabel_inl_inr (k : ℕ) (i : Fin k) :
    c4PathLabel k (.inl (.inr i)) = c4PathSeq i.val := rfl

@[simp]
theorem c4PathLabel_inr (k : ℕ) (z : Fin 1) :
    c4PathLabel k (.inr z) = c4PathSeq k := rfl

private lemma c4PathSeq_pos : ∀ i : ℕ, 0 < c4PathSeq i
  | 0 => by decide
  | 1 => by decide
  | i + 2 => sumFib_pos (by decide) (by decide) i

private lemma c4PathSeq_strictMono_from_one :
    ∀ {i j : ℕ}, 1 ≤ i → i < j → c4PathSeq i < c4PathSeq j := by
  have hmono := sumFib_strictMono (a := 16) (b := 20) (by decide) (by decide)
  intro i j hi hij
  rcases eq_or_lt_of_le hi with rfl | hi2
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
    have h16 : 16 ≤ sumFib 16 20 m := by
      simpa only [sumFib_zero] using hmono.monotone (Nat.zero_le m)
    rw [c4PathSeq_one, c4PathSeq_add_two]
    omega
  · obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
    rw [c4PathSeq_add_two, c4PathSeq_add_two]
    exact hmono (by omega)

private lemma c4PathSeq_le_of_one_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    c4PathSeq i ≤ c4PathSeq j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (c4PathSeq_strictMono_from_one hi hlt).le

private lemma c4PathSeq_inj : Function.Injective c4PathSeq := by
  intro i j heq
  wlog hij : i ≤ j
  · exact (this heq.symm (Nat.le_of_not_le hij)).symm
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj2
      · simp at heq
      · have h16 : c4PathSeq 2 ≤ c4PathSeq j := c4PathSeq_le_of_one_le (by decide) (by omega)
        have h16_val : c4PathSeq 2 = 16 := rfl
        rw [c4PathSeq_zero] at heq
        omega
    · exact absurd heq (c4PathSeq_strictMono_from_one hi hlt).ne

private lemma c4PathSeq_eq_add_succ {i : ℕ} (hi : 1 ≤ i) :
    c4PathSeq (i + 2) = c4PathSeq i + c4PathSeq (i + 1) := by
  rcases eq_or_lt_of_le hi with rfl | hi2
  · decide
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    change sumFib 16 20 (m + 2) = sumFib 16 20 m + sumFib 16 20 (m + 1)
    exact sumFib_add_two 16 20 m

private lemma c4PathSeq_add_c4PathSeq_eq_iff {i j m : ℕ} (hij : i < j) :
    c4PathSeq i + c4PathSeq j = c4PathSeq m ↔
      (i = 0 ∧ j = 1 ∧ m = 2) ∨ (1 ≤ i ∧ i + 1 = j ∧ m = j + 1) := by
  have h16 : ∀ r : ℕ, 2 ≤ r → 16 ≤ c4PathSeq r := fun r hr ↦ by
    have := c4PathSeq_le_of_one_le (by decide) hr
    have h2 : c4PathSeq 2 = 16 := rfl
    omega
  constructor
  · intro heq
    have hm2 : 2 ≤ m := by
      have hi_pos := c4PathSeq_pos i
      have hj_pos := c4PathSeq_pos j
      by_contra hlt2
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · rw [c4PathSeq_zero] at heq
        rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | hi1
        · rw [c4PathSeq_zero] at heq; omega
        · have hj2 : 2 ≤ j := by omega
          have := h16 j hj2; omega
      · rw [c4PathSeq_one] at heq
        rcases (by omega : i = 0 ∨ 1 ≤ i) with rfl | hi1
        · rw [c4PathSeq_zero] at heq; omega
        · have := c4PathSeq_le_of_one_le (by decide) hi1
          have := c4PathSeq_one
          omega
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [c4PathSeq_zero] at heq
      rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | rfl | hj4
      · have hm_eq : c4PathSeq m = c4PathSeq 2 := by rw [← heq]; decide
        exact Or.inl ⟨rfl, rfl, c4PathSeq_inj hm_eq⟩
      · change 12 + 16 = c4PathSeq m at heq
        rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
        · simp at heq
        · change 12 + 16 = sumFib 16 20 1 at heq; simp at heq
        · have := c4PathSeq_le_of_one_le (by decide) hm4
          have h4 : c4PathSeq 4 = 36 := by decide
          omega
      · change 12 + 20 = c4PathSeq m at heq
        rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
        · simp at heq
        · change 12 + 20 = sumFib 16 20 1 at heq; simp at heq
        · have := c4PathSeq_le_of_one_le (by decide) hm4
          have h4 : c4PathSeq 4 = 36 := by decide
          omega
      · have hlow : c4PathSeq j < 12 + c4PathSeq j := by omega
        have hhigh : 12 + c4PathSeq j < c4PathSeq (j + 1) := by
          have hjrec : c4PathSeq (j + 1) = c4PathSeq (j - 1) + c4PathSeq j := by
            have := c4PathSeq_eq_add_succ (i := j - 1) (by omega)
            simpa [show j - 1 + 2 = j + 1 from by omega,
              show j - 1 + 1 = j from by omega] using this
          have h16' := h16 (j - 1) (by omega)
          omega
        rcases Nat.lt_trichotomy m j with hmj | rfl | hmj
        · rcases Nat.eq_zero_or_pos m with rfl | hm1
          · omega
          · have := c4PathSeq_strictMono_from_one hm1 hmj; omega
        · omega
        · have := c4PathSeq_le_of_one_le (by omega : 1 ≤ j + 1) hmj; omega
    · rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
      · rw [c4PathSeq_one] at heq
        rcases (by omega : j = 2 ∨ j = 3 ∨ 4 ≤ j) with rfl | rfl | hj4
        · have hm_eq : c4PathSeq m = c4PathSeq 3 := by rw [← heq]; decide
          exact Or.inr ⟨le_rfl, rfl, c4PathSeq_inj hm_eq⟩
        · change 4 + 20 = c4PathSeq m at heq
          rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
          · simp at heq
          · change 4 + 20 = sumFib 16 20 1 at heq; simp at heq
          · have := c4PathSeq_le_of_one_le (by decide) hm4
            have h4 : c4PathSeq 4 = 36 := by decide
            omega
        · have hlow : c4PathSeq j < 4 + c4PathSeq j := by omega
          have hhigh : 4 + c4PathSeq j < c4PathSeq (j + 1) := by
            have hjrec : c4PathSeq (j + 1) = c4PathSeq (j - 1) + c4PathSeq j := by
              have := c4PathSeq_eq_add_succ (i := j - 1) (by omega)
              simpa [show j - 1 + 2 = j + 1 from by omega,
                show j - 1 + 1 = j from by omega] using this
            have h16' := h16 (j - 1) (by omega)
            omega
          rcases Nat.lt_trichotomy m j with hmj | rfl | hmj
          · have := c4PathSeq_strictMono_from_one (by omega) hmj; omega
          · omega
          · have := c4PathSeq_le_of_one_le (by omega : 1 ≤ j + 1) hmj; omega
      · obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
        obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
        obtain ⟨c, rfl⟩ : ∃ c, m = c + 2 := ⟨m - 2, by omega⟩
        rw [c4PathSeq_add_two, c4PathSeq_add_two, c4PathSeq_add_two] at heq
        obtain ⟨hc, hab⟩ := (sumFib_add_eq_iff (by decide) (by decide) (by omega : a < b)).mp heq
        exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨hi, rfl, rfl⟩)
    · decide
    · exact (c4PathSeq_eq_add_succ hi).symm

private lemma c4VertVal_add_c4PathSeq_ne (u : Fin 4) (i m : ℕ) :
    (![1, 3, 9, 11] : Fin 4 → ℕ) u + c4PathSeq i ≠ c4PathSeq m := by
  have h16 : ∀ r : ℕ, 2 ≤ r → 16 ≤ c4PathSeq r := fun r hr ↦ by
    have := c4PathSeq_le_of_one_le (by decide) hr
    have h2 : c4PathSeq 2 = 16 := rfl
    omega
  have hc4_bound : 1 ≤ (![1, 3, 9, 11] : Fin 4 → ℕ) u ∧
      (![1, 3, 9, 11] : Fin 4 → ℕ) u ≤ 11 := by
    induction u using fin4_cases <;> decide
  intro heq
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | hi4
  · rw [c4PathSeq_zero] at heq
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with
      rfl | rfl | rfl | rfl | hm4
    · rw [c4PathSeq_zero] at heq; omega
    · rw [c4PathSeq_one] at heq; omega
    · change ![1, 3, 9, 11] u + 12 = 16 at heq; induction u using fin4_cases <;> simp at heq
    · change ![1, 3, 9, 11] u + 12 = 20 at heq; induction u using fin4_cases <;> simp at heq
    · have := c4PathSeq_le_of_one_le (by decide) hm4
      have h4 : c4PathSeq 4 = 36 := by decide
      omega
  · rw [c4PathSeq_one] at heq
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with
      rfl | rfl | rfl | rfl | hm4
    · change ![1, 3, 9, 11] u + 4 = 12 at heq; induction u using fin4_cases <;> simp at heq
    · rw [c4PathSeq_one] at heq; omega
    · change ![1, 3, 9, 11] u + 4 = 16 at heq; induction u using fin4_cases <;> simp at heq
    · change ![1, 3, 9, 11] u + 4 = 20 at heq; induction u using fin4_cases <;> simp at heq
    · have := c4PathSeq_le_of_one_le (by decide) hm4
      have h4 : c4PathSeq 4 = 36 := by decide
      omega
  · have h2 : c4PathSeq 2 = 16 := rfl
    rw [h2] at heq
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with
      rfl | rfl | rfl | rfl | hm4
    · rw [c4PathSeq_zero] at heq; omega
    · rw [c4PathSeq_one] at heq; omega
    · rw [h2] at heq; omega
    · change ![1, 3, 9, 11] u + 16 = 20 at heq; induction u using fin4_cases <;> simp at heq
    · have := c4PathSeq_le_of_one_le (by decide) hm4
      have h4 : c4PathSeq 4 = 36 := by decide
      omega
  · have h3 : c4PathSeq 3 = 20 := by decide
    rw [h3] at heq
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ 4 ≤ m) with
      rfl | rfl | rfl | rfl | hm4
    · rw [c4PathSeq_zero] at heq; omega
    · rw [c4PathSeq_one] at heq; omega
    · have h2 : c4PathSeq 2 = 16 := rfl; rw [h2] at heq; omega
    · rw [h3] at heq; omega
    · have := c4PathSeq_le_of_one_le (by decide) hm4
      have h4 : c4PathSeq 4 = 36 := by decide
      omega
  · have hlow : c4PathSeq i < (![1, 3, 9, 11] : Fin 4 → ℕ) u + c4PathSeq i := by omega
    have hhigh : (![1, 3, 9, 11] : Fin 4 → ℕ) u + c4PathSeq i < c4PathSeq (i + 1) := by
      have hirec : c4PathSeq (i + 1) = c4PathSeq (i - 1) + c4PathSeq i := by
        have := c4PathSeq_eq_add_succ (i := i - 1) (by omega)
        simpa [show i - 1 + 2 = i + 1 from by omega,
          show i - 1 + 1 = i from by omega] using this
      have h16' := h16 (i - 1) (by omega)
      omega
    rcases Nat.lt_trichotomy m i with hmi | rfl | hmi
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · have := h16 i (by omega); rw [c4PathSeq_zero] at heq; omega
      · have := c4PathSeq_strictMono_from_one hm1 hmi; omega
    · omega
    · have := c4PathSeq_le_of_one_le (by omega : 1 ≤ i + 1) hmi; omega

/-- For every `k ≥ 3`, `c4PathLabel k` is a valid `1`-isolate sum labelling of
`(cycleGraph 4 ⊕g pathGraph k) ⊕g ⊥₁`. -/
theorem isSumLabeling_c4PathLabel {k : ℕ} (hk : 3 ≤ k) :
    IsSumLabeling ((cycleGraph 4 ⊕g pathGraph k) ⊕g (⊥ : SimpleGraph (Fin 1)))
      (c4PathLabel k) := by
  have hc4_bound : ∀ u : Fin 4,
      1 ≤ (![1, 3, 9, 11] : Fin 4 → ℕ) u ∧ (![1, 3, 9, 11] : Fin 4 → ℕ) u ≤ 11 := fun u ↦ by
    induction u using fin4_cases <;> decide
  have hc4_ne_seq : ∀ (u : Fin 4) (m : ℕ), (![1, 3, 9, 11] : Fin 4 → ℕ) u ≠ c4PathSeq m := by
    intro u m heq
    rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | hm2
    · rw [c4PathSeq_zero] at heq; have := (hc4_bound u).2; omega
    · rw [c4PathSeq_one] at heq; induction u using fin4_cases <;> simp at heq
    · have := c4PathSeq_le_of_one_le (by decide) hm2
      have h2 : c4PathSeq 2 = 16 := rfl
      have := (hc4_bound u).2
      omega
  have h16 : ∀ r : ℕ, 2 ≤ r → 16 ≤ c4PathSeq r := fun r hr ↦ by
    have := c4PathSeq_le_of_one_le (by decide) hr
    have h2 : c4PathSeq 2 = 16 := rfl
    omega
  have hmax_k : ∀ x : Fin 4 ⊕ Fin k, c4PathLabel k (.inl x) < c4PathSeq k := by
    rintro (u | i)
    · simp only [c4PathLabel_inl_inl]
      have := (hc4_bound u).2
      have hk20 := c4PathSeq_le_of_one_le (by decide) (by omega : 3 ≤ k)
      have h3 : c4PathSeq 3 = 20 := by decide
      omega
    · simp only [c4PathLabel_inl_inr]
      rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
      · rw [hi0, c4PathSeq_zero]
        have hk20 := c4PathSeq_le_of_one_le (by decide) (by omega : 3 ≤ k)
        have h3 : c4PathSeq 3 = 20 := by decide
        omega
      · exact c4PathSeq_strictMono_from_one hi1 i.isLt
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((u | i) | _)
    · simp only [c4PathLabel_inl_inl]; exact (hc4_bound u).1
    · simp only [c4PathLabel_inl_inr]; exact c4PathSeq_pos i.val
    · simp only [c4PathLabel_inr]; exact c4PathSeq_pos k
  · rintro ((u | i) | _) ((v | j) | _) heq
    · induction u using fin4_cases <;> induction v using fin4_cases <;>
        simp only [c4PathLabel_inl_inl] at heq <;> first | rfl | exact absurd heq (by decide)
    · exact absurd heq (hc4_ne_seq u j.val)
    · exact absurd heq (hc4_ne_seq u k)
    · exact absurd heq.symm (hc4_ne_seq v i.val)
    · simp only [c4PathLabel_inl_inr] at heq
      exact congrArg (Sum.inl : Fin 4 ⊕ Fin k → (Fin 4 ⊕ Fin k) ⊕ Fin 1)
        (congrArg (Sum.inr : Fin k → Fin 4 ⊕ Fin k) (Fin.ext (c4PathSeq_inj heq)))
    · simp only [c4PathLabel_inl_inr, c4PathLabel_inr] at heq
      have := c4PathSeq_inj heq
      omega
    · exact absurd heq.symm (hc4_ne_seq v k)
    · simp only [c4PathLabel_inl_inr, c4PathLabel_inr] at heq
      have := c4PathSeq_inj heq
      omega
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  · rintro (u | i) (v | j) huv
    · have huv' : u ≠ v := fun h ↦ huv (congrArg Sum.inl h)
      rw [sum_adj_inl]
      constructor
      · intro hadj
        induction u using fin4_cases <;> induction v using fin4_cases
        all_goals first
          | exact absurd hadj (by decide)
          | exact ⟨.inl (.inr ⟨1, by omega⟩),
              by simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr]; decide⟩
          | exact ⟨.inl (.inr ⟨0, by omega⟩),
              by simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr]; decide⟩
          | (by_cases hk3 : k = 3
             · subst hk3
               exact ⟨.inr 0, by simp only [c4PathLabel_inl_inl, c4PathLabel_inr]; decide⟩
             · exact ⟨.inl (.inr ⟨3, by omega⟩),
                 by simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr]; decide⟩)
      · rintro ⟨(w | m) | _, hw⟩
        · simp only [c4PathLabel_inl_inl] at hw
          induction u using fin4_cases <;> induction v using fin4_cases <;>
            induction w using fin4_cases <;>
            first | exact absurd rfl huv' | exact absurd hw (by decide)
        · simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr] at hw
          rcases (by omega : m.val = 0 ∨ m.val = 1 ∨ 2 ≤ m.val) with hm0 | hm1 | hm2
          · rw [hm0, c4PathSeq_zero] at hw
            induction u using fin4_cases <;> induction v using fin4_cases <;>
              first | exact absurd rfl huv' | exact absurd hw (by decide) | decide
          · rw [hm1, c4PathSeq_one] at hw
            induction u using fin4_cases <;> induction v using fin4_cases <;>
              first | exact absurd rfl huv' | exact absurd hw (by decide) | decide
          · have h16' := h16 m.val hm2
            rcases (by omega : m.val = 2 ∨ m.val = 3 ∨ 4 ≤ m.val) with hm2' | hm3 | hm4
            · rw [hm2'] at hw
              have h2 : c4PathSeq 2 = 16 := rfl; rw [h2] at hw
              induction u using fin4_cases <;> induction v using fin4_cases <;>
                first | exact absurd rfl huv' | exact absurd hw (by decide)
            · rw [hm3] at hw
              have h3 : c4PathSeq 3 = 20 := by decide
              rw [h3] at hw
              induction u using fin4_cases <;> induction v using fin4_cases <;>
                first | exact absurd rfl huv' | exact absurd hw (by decide) | decide
            · have := c4PathSeq_le_of_one_le (by decide) hm4
              have h4 : c4PathSeq 4 = 36 := by decide
              have := (hc4_bound u).2; have := (hc4_bound v).2
              omega
        · simp only [c4PathLabel_inl_inl, c4PathLabel_inr] at hw
          by_cases hk3 : k = 3
          · subst hk3
            have h3 : c4PathSeq 3 = 20 := by decide
            rw [h3] at hw
            induction u using fin4_cases <;> induction v using fin4_cases <;>
              first | exact absurd rfl huv' | exact absurd hw (by decide) | decide
          · have hk4 := c4PathSeq_le_of_one_le (by decide) (by omega : 4 ≤ k)
            have h4 : c4PathSeq 4 = 36 := by decide
            have := (hc4_bound u).2; have := (hc4_bound v).2
            omega
    · simp only [sum_adj, false_iff, not_exists]
      rintro ((w | m) | _) hz
      · simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr] at hz
        have := (hc4_bound u).1; have := (hc4_bound w).2
        rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ 2 ≤ j.val) with hj0 | hj1 | hj2
        · rw [hj0, c4PathSeq_zero] at hz; omega
        · rw [hj1, c4PathSeq_one] at hz
          induction u using fin4_cases <;> induction w using fin4_cases <;>
            exact absurd hz (by decide)
        · have := h16 j.val hj2; omega
      · exact c4VertVal_add_c4PathSeq_ne u j.val m.val hz
      · exact c4VertVal_add_c4PathSeq_ne u j.val k hz
    · simp only [sum_adj, false_iff, not_exists]
      rintro ((w | m) | _) hz
      · simp only [c4PathLabel_inl_inl, c4PathLabel_inl_inr] at hz
        have := (hc4_bound v).1; have := (hc4_bound w).2
        rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with hi0 | hi1 | hi2
        · rw [hi0, c4PathSeq_zero] at hz; omega
        · rw [hi1, c4PathSeq_one] at hz
          induction v using fin4_cases <;> induction w using fin4_cases <;>
            exact absurd hz (by decide)
        · have := h16 i.val hi2; omega
      · exact c4VertVal_add_c4PathSeq_ne v i.val m.val (by rw [add_comm]; exact hz)
      · exact c4VertVal_add_c4PathSeq_ne v i.val k (by rw [add_comm]; exact hz)
    · have hij : i ≠ j := fun h ↦ huv (congrArg Sum.inr h)
      have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
      rw [sum_adj_inr, pathGraph_adj]
      constructor
      · intro hadj
        rcases hadj with h | h
        · have hsum : c4PathSeq i.val + c4PathSeq j.val = c4PathSeq (j.val + 1) := by
            rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
            · have hj1 : j.val = 1 := by omega
              rw [hi0, hj1]; decide
            · have := c4PathSeq_eq_add_succ hi1
              rw [show i.val + 2 = j.val + 1 from by omega, h] at this
              exact this.symm
          by_cases hjk : j.val + 1 = k
          · exact ⟨.inr 0, by simp [c4PathLabel, hsum, hjk]⟩
          · exact ⟨.inl (.inr ⟨j.val + 1, by omega⟩), by simp [c4PathLabel, hsum]⟩
        · have hsum : c4PathSeq i.val + c4PathSeq j.val = c4PathSeq (i.val + 1) := by
            rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
            · have hi1 : i.val = 1 := by omega
              rw [hj0, hi1]; decide
            · have := c4PathSeq_eq_add_succ hj1
              rw [show j.val + 2 = i.val + 1 from by omega, h, add_comm (c4PathSeq j.val)] at this
              exact this.symm
          by_cases hik : i.val + 1 = k
          · exact ⟨.inr 0, by simp [c4PathLabel, hsum, hik]⟩
          · exact ⟨.inl (.inr ⟨i.val + 1, by omega⟩), by simp [c4PathLabel, hsum]⟩
      · rintro ⟨(w | m) | _, hw⟩
        · simp only [c4PathLabel_inl_inr, c4PathLabel_inl_inl] at hw
          have := (hc4_bound w).2
          have hi_pos := c4PathSeq_pos i.val
          have hj_pos := c4PathSeq_pos j.val
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rcases Nat.eq_zero_or_pos i.val with hi0 | hi1
            · have := c4PathSeq_le_of_one_le (by decide) (by omega : 1 ≤ j.val)
              have h1 : c4PathSeq 1 = 4 := rfl
              rw [hi0, c4PathSeq_zero] at hw; omega
            · have := h16 j.val (by omega); omega
          · rcases Nat.eq_zero_or_pos j.val with hj0 | hj1
            · have := c4PathSeq_le_of_one_le (by decide) (by omega : 1 ≤ i.val)
              have h1 : c4PathSeq 1 = 4 := rfl
              rw [hj0, c4PathSeq_zero] at hw; omega
            · have := h16 i.val (by omega); omega
        · simp only [c4PathLabel_inl_inr] at hw
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rcases (c4PathSeq_add_c4PathSeq_eq_iff hlt).mp hw with
              ⟨hi0, hj1, _⟩ | ⟨_, hij', _⟩
            · exact Or.inl (by omega)
            · exact Or.inl hij'
          · rw [add_comm] at hw
            rcases (c4PathSeq_add_c4PathSeq_eq_iff hgt).mp hw with
              ⟨hj0, hi1, _⟩ | ⟨_, hji', _⟩
            · exact Or.inr (by omega)
            · exact Or.inr hji'
        · simp only [c4PathLabel_inl_inr, c4PathLabel_inr] at hw
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · rcases (c4PathSeq_add_c4PathSeq_eq_iff hlt).mp hw with
              ⟨hi0, hj1, _⟩ | ⟨_, hij', _⟩
            · exact Or.inl (by omega)
            · exact Or.inl hij'
          · rw [add_comm] at hw
            rcases (c4PathSeq_add_c4PathSeq_eq_iff hgt).mp hw with
              ⟨hj0, hi1, _⟩ | ⟨_, hji', _⟩
            · exact Or.inr (by omega)
            · exact Or.inr hji'
  · intro x _ z hz
    have hlt := hmax_k x
    have hpos : 0 < c4PathLabel k (.inl x) := by
      rcases x with u | i
      · exact (hc4_bound u).1
      · exact c4PathSeq_pos i.val
    have hle : c4PathLabel k z ≤ c4PathSeq k := by
      rcases z with y | _
      · exact (hmax_k y).le
      · exact le_rfl
    change c4PathLabel k (.inl x) + c4PathSeq k = c4PathLabel k z at hz
    omega
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- For every `k ≥ 3`, `(cycleGraph 4 ⊕g pathGraph k).sumNumber = 1`. -/
theorem sumNumber_cycleGraph_four_sum_pathGraph {k : ℕ} (hk : 3 ≤ k) :
    sumNumber (cycleGraph 4 ⊕g pathGraph k) = 1 := by
  have : Nonempty (Fin 4 ⊕ Fin k) := ⟨.inl 0⟩
  have hnoiso : (cycleGraph 4 ⊕g pathGraph k).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (by decide))
      (hasNoIsolatedVertices_pathGraph (by omega))
  exact le_antisymm
    (sumNumber_le_of_isSumLabeling (isSumLabeling_c4PathLabel hk))
    (sumNumber_pos_of_hasNoIsolatedVertices hnoiso)

end C4PlusLongPath

/-! ### 2. Small-Range Concrete Witnesses (`k = 3, 4, 5`) and `σ(C₄ + 2P₂) = 1` -/

section SmallWitnessesAndTwoEdges

/-- Concrete `1`-isolate sum labelling `(1, 3, 9, 11; 12, 4, 16; 20)` of
`(cycleGraph 4 ⊕g pathGraph 3) ⊕g ⊥₁`. -/
theorem isSumLabeling_c4_p3_witness :
    IsSumLabeling ((cycleGraph 4 ⊕g pathGraph 3) ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (Sum.elim ![1, 3, 9, 11] ![12, 4, 16]) ![20]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((v | p) | i)
    · fin_cases v <;> decide
    · fin_cases p <;> decide
    · rw [Subsingleton.elim i 0]; decide
  · rintro ((u | p) | i) ((v | q) | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> fin_cases q <;> simp_all
    · rw [Subsingleton.elim j 0] at heq; fin_cases u <;> simp_all
    · fin_cases p <;> fin_cases v <;> simp_all
    · fin_cases p <;> fin_cases q <;> simp_all
    · rw [Subsingleton.elim j 0] at heq; fin_cases p <;> simp_all
    · rw [Subsingleton.elim i 0] at heq; fin_cases v <;> simp_all
    · rw [Subsingleton.elim i 0] at heq; fin_cases q <;> simp_all
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  · rintro (u | p) (v | q) huv
    · fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd rfl huv
        | decide
    · fin_cases u <;> fin_cases q <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim k 0]; simp)
    · fin_cases p <;> fin_cases v <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim k 0]; simp)
    · fin_cases p <;> fin_cases q
      all_goals first
        | exact absurd rfl huv
        | decide
  · rintro (u | p) i z
    · rw [Subsingleton.elim i 0]
      fin_cases u <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim j 0]; simp)
    · rw [Subsingleton.elim i 0]
      fin_cases p <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim j 0]; simp)
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- Smaller-range `1`-isolate sum labelling `(1, 2, 6, 11; 17, 3, 8, 12; 20)` of
`(cycleGraph 4 ⊕g pathGraph 4) ⊕g ⊥₁`. -/
theorem isSumLabeling_c4_p4_small_witness :
    IsSumLabeling ((cycleGraph 4 ⊕g pathGraph 4) ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (Sum.elim ![1, 2, 6, 11] ![17, 3, 8, 12]) ![20]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((v | p) | i)
    · fin_cases v <;> decide
    · fin_cases p <;> decide
    · rw [Subsingleton.elim i 0]; decide
  · rintro ((u | p) | i) ((v | q) | j) heq
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases u <;> fin_cases q <;> simp_all
    · rw [Subsingleton.elim j 0] at heq; fin_cases u <;> simp_all
    · fin_cases p <;> fin_cases v <;> simp_all
    · fin_cases p <;> fin_cases q <;> simp_all
    · rw [Subsingleton.elim j 0] at heq; fin_cases p <;> simp_all
    · rw [Subsingleton.elim i 0] at heq; fin_cases v <;> simp_all
    · rw [Subsingleton.elim i 0] at heq; fin_cases q <;> simp_all
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  · rintro (u | p) (v | q) huv
    · fin_cases u <;> fin_cases v
      all_goals first
        | exact absurd rfl huv
        | decide
    · fin_cases u <;> fin_cases q <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim k 0]; simp)
    · fin_cases p <;> fin_cases v <;>
        simp only [sum_adj, false_iff, not_exists] <;>
        rintro ((w | r) | k) <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim k 0]; simp)
    · fin_cases p <;> fin_cases q
      all_goals first
        | exact absurd rfl huv
        | decide
  · rintro (u | p) i z
    · rw [Subsingleton.elim i 0]
      fin_cases u <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim j 0]; simp)
    · rw [Subsingleton.elim i 0]
      fin_cases p <;> rcases z with (w | r) | j <;>
        first | (fin_cases w <;> simp) | (fin_cases r <;> simp) |
          (rw [Subsingleton.elim j 0]; simp)
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- Smaller-range `1`-isolate sum labelling `(2, 5, 8, 11; 26, 13, 7, 19, 20; 39)` of
`(cycleGraph 4 ⊕g pathGraph 5) ⊕g ⊥₁`. -/
theorem isSumLabeling_c4_p5_small_witness :
    IsSumLabeling ((cycleGraph 4 ⊕g pathGraph 5) ⊕g (⊥ : SimpleGraph (Fin 1)))
      (Sum.elim (Sum.elim ![2, 5, 8, 11] ![26, 13, 7, 19, 20]) ![39]) := by
  refine isSumLabeling_sum_bot_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ((u | v) | i)
    · fin_cases u <;> decide
    · fin_cases v <;> decide
    · rw [Subsingleton.elim i 0]; decide
  · rintro ((u | v) | i) ((u' | v') | j) heq
    · fin_cases u <;> fin_cases u' <;> first | rfl | exact absurd heq (by decide)
    · fin_cases u <;> fin_cases v' <;> exact absurd heq (by decide)
    · rw [Subsingleton.elim j 0] at heq
      fin_cases u <;> exact absurd heq (by decide)
    · fin_cases v <;> fin_cases u' <;> exact absurd heq (by decide)
    · fin_cases v <;> fin_cases v' <;> first | rfl | exact absurd heq (by decide)
    · rw [Subsingleton.elim j 0] at heq
      fin_cases v <;> exact absurd heq (by decide)
    · rw [Subsingleton.elim i 0] at heq
      fin_cases u' <;> exact absurd heq (by decide)
    · rw [Subsingleton.elim i 0] at heq
      fin_cases v' <;> exact absurd heq (by decide)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  · rintro (u | v) (u' | v') huv
    · rw [sum_adj_inl]
      fin_cases u <;> fin_cases u'
      all_goals
        try exact absurd rfl huv
      all_goals
        constructor
        · intro hadj
          first
            | exact absurd hadj (by decide)
            | exact ⟨.inl (.inr 2), by decide⟩
            | exact ⟨.inl (.inr 1), by decide⟩
            | exact ⟨.inl (.inr 3), by decide⟩
        · rintro ⟨(w | w') | k, hw⟩
          · fin_cases w <;> revert hw <;> decide
          · fin_cases w' <;> revert hw <;> decide
          · rw [Subsingleton.elim k 0] at hw; revert hw; decide
    · simp only [sum_adj, false_iff, not_exists]
      rintro ((w | w') | k) hw
      · fin_cases u <;> fin_cases v' <;> fin_cases w <;> revert hw <;> decide
      · fin_cases u <;> fin_cases v' <;> fin_cases w' <;> revert hw <;> decide
      · rw [Subsingleton.elim k 0] at hw
        fin_cases u <;> fin_cases v' <;> revert hw <;> decide
    · simp only [sum_adj, false_iff, not_exists]
      rintro ((w | w') | k) hw
      · fin_cases v <;> fin_cases u' <;> fin_cases w <;> revert hw <;> decide
      · fin_cases v <;> fin_cases u' <;> fin_cases w' <;> revert hw <;> decide
      · rw [Subsingleton.elim k 0] at hw
        fin_cases v <;> fin_cases u' <;> revert hw <;> decide
    · rw [sum_adj_inr]
      fin_cases v <;> fin_cases v'
      all_goals
        try exact absurd rfl huv
      all_goals
        constructor
        · intro hadj
          first
            | exact absurd hadj (by decide)
            | exact ⟨.inr 0, by decide⟩
            | exact ⟨.inl (.inr 4), by decide⟩
            | exact ⟨.inl (.inr 0), by decide⟩
        · rintro ⟨(w | w') | k, hw⟩
          · fin_cases w <;> revert hw <;> decide
          · fin_cases w' <;> revert hw <;> decide
          · rw [Subsingleton.elim k 0] at hw; revert hw; decide
  · rintro (u | v) i ((w | w') | k) hz
    · rw [Subsingleton.elim i 0] at hz
      fin_cases u <;> fin_cases w <;> revert hz <;> decide
    · rw [Subsingleton.elim i 0] at hz
      fin_cases u <;> fin_cases w' <;> revert hz <;> decide
    · rw [Subsingleton.elim i 0, Subsingleton.elim k 0] at hz
      fin_cases u <;> revert hz <;> decide
    · rw [Subsingleton.elim i 0] at hz
      fin_cases v <;> fin_cases w <;> revert hz <;> decide
    · rw [Subsingleton.elim i 0] at hz
      fin_cases v <;> fin_cases w' <;> revert hz <;> decide
    · rw [Subsingleton.elim i 0, Subsingleton.elim k 0] at hz
      fin_cases v <;> revert hz <;> decide
  · intro i j hij _
    exact absurd (Subsingleton.elim i j) hij

/-- The disjoint union `(cycleGraph 4 ⊕g pathGraph 2) ⊕g pathGraph 2` has sum number `1`. -/
theorem sumNumber_cycleGraph_four_sum_two_pathGraph_two :
    sumNumber ((cycleGraph 4 ⊕g pathGraph 2) ⊕g pathGraph 2) = 1 := by
  have hnoiso : (cycleGraph 4 ⊕g pathGraph 2).HasNoIsolatedVertices :=
    hasNoIsolatedVertices_sum (hasNoIsolatedVertices_cycleGraph (by decide))
      (hasNoIsolatedVertices_pathGraph (by decide))
  refine sumNumber_sum_pathGraph_of_sumNumber_eq_two hnoiso
    sumNumber_cycleGraph_four_sum_pathGraph_two
    isSumLabeling_cycleGraph_four_sum_pathGraph_two_sum_bot_two ?_ (by decide)
  rintro (u | p) (v | q) _ h
  all_goals dsimp only [Sum.elim_inl, Sum.elim_inr] at h
  · induction u using fin4_cases <;> induction v using fin4_cases <;> simp at h
  · induction u using fin4_cases <;> fin_cases q <;> simp at h
  · fin_cases p <;> induction v using fin4_cases <;> simp at h
  · fin_cases p <;> fin_cases q <;> simp at h

end SmallWitnessesAndTwoEdges

end Papers.arxiv_2301_02178
