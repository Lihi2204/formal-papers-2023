module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Xu, Jianqiang Zhao, "On Some Unramified
   Families of Motivic Euler Sums", arXiv:2309.06925, https://arxiv.org/abs/2309.06925. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06925.PeriodSixWords

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 1 (`thm:bar21Motivic`): Unramifiedness of $\{1, \overline{2}\}_\ell$ Families

This module proves Theorem 1.2 (`thm:bar21Motivic`) of Ce Xu and Jianqiang Zhao, *On some
unramified families of motivic Euler sums* (`arXiv:2309.06925v1`), without assuming
`MultipleZeta.HiroseSatoAlternatingTwoOneConjecture`.

## Main declarations

- `Papers.arxiv_2309_06925.pWord6_cutSum_mod_five`,
  `Papers.arxiv_2309_06925.pWord6_cutSum_mod_three`,
  `Papers.arxiv_2309_06925.pWord6_cutSum_mod_one`: exact Goncharov cut-sum formulas on
  `pWord6 a s₀ N` for odd $r \equiv 5, 3, 1 \pmod 6$.
- `Papers.arxiv_2309_06925.pWord6_isUnramified`: strong-induction proof on weight $w = a + N$
  that every valid period-6 motivic iterated integral is unramified.
- `Papers.arxiv_2309_06925.thm_bar21Motivic`: for all $a, \ell \in \mathbb{N}$,
  $\zeta_a^{\mathfrak{m}}(\{\overline{2}, 1\}_\ell)$,
  $\zeta_a^{\mathfrak{m}}(\{\overline{2}, 1\}_\ell, \overline{2})$,
  $\zeta_a^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$, and
  $\zeta_a^{\mathfrak{m}}(\{1, \overline{2}\}_\ell, 1)$ are all unramified.

## Source correspondence

Corresponds to Section 1 (`\label{thm:bar21Motivic}`) and Sections 5--6 of
`main.tex` (`arXiv:2309.06925v1`):
- Theorem 1.2 (`\label{thm:bar21Motivic}`): `thm_bar21Motivic`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section PeriodSixDerivations

private lemma mod_six_split (n : ℕ) :
    n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
  omega

/-- Exact cut sum on `pWord6 a s₀ N` when $r \equiv 5 \pmod{6}$. -/
theorem pWord6_cutSum_mod_five {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hrN : r ≤ N) (hr5 : r % 6 = 5) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) =
      if s₀ = 1 then
        motivicProjLie r (motivicIterInt .zero (pWord6 0 1 r) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (pWord6 a 0 (N - r)) .pos
      else if s₀ = 4 then
        motivicProjLie r (motivicIterInt .zero (pWord6 0 1 r) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (pWord6 a 3 (N - r)) .pos
      else 0 := by
  set w := pWord6 a s₀ N
  have hlen : w.length = a + N := length_pWord6 a s₀ N
  have hzero : ∀ m ∈ Finset.range (N + 1 - r), m ≠ 0 → cutTerm r .zero w .pos (a + m) = 0 := by
    intro m hm hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    refine cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_
    rw [cutLeft_pWord6_add_of_pos hm1 (by omega), cutRight_pWord6_add he hm_le,
      ← periodSixLetter_mod_six (s₀ + m + 5), ← periodSixLetter_mod_six (s₀ + m + r),
      show (s₀ + m + r) % 6 = (s₀ + m + 5) % 6 by omega]
  have hsum : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      cutTerm r .zero w .pos (a + 0) :=
    Finset.sum_eq_single 0 (fun m hm hm0 ↦ hzero m hm hm0)
      (fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0)
  dsimp only [w] at hsum ⊢
  rw [hsum, cutTerm_def, cutRight_pWord6_add he (m := 0) (by simpa using hrN),
    cutSub_pWord6_add (m := 0) (by simpa using hrN), add_zero, cutLeft_pWord6_add_zero,
    cutQuot_pWord6_zero hrN, add_zero]
  rcases hs₀ with rfl | rfl | rfl | rfl
  · have hz : periodSixLetter (0 + r) = .zero := by
      rw [← periodSixLetter_mod_six, show (0 + r) % 6 = 5 by omega]; decide
    rw [hz, motivicIterInt_self _ (List.ne_nil_of_length_pos (by rw [length_pWord6]; omega)),
      map_zero, zero_tmul]
    simp
  · have hp : periodSixLetter (1 + r) = .pos := by
      rw [← periodSixLetter_mod_six, show (1 + r) % 6 = 0 by omega]; decide
    rw [hp, ← pWord6_mod_six a (1 + r) (N - r), show (1 + r) % 6 = 0 by omega]
    simp
  · have hz : periodSixLetter (3 + r) = .zero := by
      rw [← periodSixLetter_mod_six, show (3 + r) % 6 = 2 by omega]; decide
    rw [hz, motivicIterInt_self _ (List.ne_nil_of_length_pos (by rw [length_pWord6]; omega)),
      map_zero, zero_tmul]
    simp
  · have hn : periodSixLetter (4 + r) = .neg := by
      rw [← periodSixLetter_mod_six, show (4 + r) % 6 = 3 by omega]; decide
    rw [hn, motivicIterInt_zero_neg, pWord6_negateWord,
      ← pWord6_mod_six 0 (4 + 3) r, show (4 + 3) % 6 = 1 by decide,
      ← pWord6_mod_six a (4 + r) (N - r), show (4 + r) % 6 = 3 by omega]
    simp

/-- Exact cut sum on `pWord6 a s₀ N` when $r \equiv 3 \pmod{6}$. -/
theorem pWord6_cutSum_mod_three {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hrN : r ≤ N) (hr3 : r % 6 = 3) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) =
      motivicProjLie r
          (motivicIterInt .zero (pWord6 0 (if s₀ = 0 ∨ s₀ = 3 then 3 else 4) r) .pos) ⊗ₜ[ℚ]
        motivicIterInt .zero (pWord6 a ((s₀ + 3) % 6) (N - r)) .pos := by
  set w := pWord6 a s₀ N
  have hlen : w.length = a + N := length_pWord6 a s₀ N
  let τ : ℕ → ℕ := fun m ↦
    let t := (s₀ + m) % 6
    if t = 2 ∨ t = 5 then m + 1 else m - 1
  have hsurv : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      ∑ m ∈ ({0} : Finset ℕ), cutTerm r .zero w .pos (a + m) := by
    refine sum_range_eq_sum_survivors (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m))
      {0} (fun m hm ↦ by rw [Finset.mem_singleton] at hm; subst hm; omega) τ ?_
    intro m hm hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by simpa using hm0)
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    rcases mod_six_split (s₀ + m) with ht | ht | ht | ht | ht | ht
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 6 = 5 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm]; omega,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_rev_back he hodd hm1 hm_le ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + (m - 1)),
          ← periodSixLetter_mod_six (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 6 = 5 by omega, show (s₀ + (m - 1) + r) % 6 = 2 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), ← periodSixLetter_mod_six (s₀ + m + 5),
          show (s₀ + m + 5) % 6 = 5 by omega, show (s₀ + (m - 1) + r) % 6 = 2 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m - 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m - 1) + 5),
          show (s₀ + m + r) % 6 = 3 by omega, show (s₀ + (m - 1) + 5) % 6 = 4 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), cutRight_pWord6_add he hm_le,
          ← periodSixLetter_mod_six (s₀ + m + 5), ← periodSixLetter_mod_six (s₀ + m + r),
          show (s₀ + m + 5) % 6 = 0 by omega, show (s₀ + m + r) % 6 = 4 by omega]
        decide
      · rw [cutSub_pWord6_add hm_le]
        exact pWord6_cutSub_antisymm (by omega)
    · have hm_lt : m + 1 + r ≤ N := by
        have hne : m + r ≠ N := by
          intro hEq
          have := he
          rw [isValidEnd6_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 6 = 3 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_add_eq_zero_of_reverse he hodd hm_lt ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + m), ← periodSixLetter_mod_six (s₀ + m + r),
          ht, show (s₀ + m + r) % 6 = 5 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m + 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m + 1) + 5),
          show (s₀ + (m + 1) + 5) % 6 = 2 by omega, show (s₀ + m + r) % 6 = 5 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega),
          ← periodSixLetter_mod_six (s₀ + m + 5),
          show (s₀ + m + 1 + r) % 6 = 0 by omega, show (s₀ + m + 5) % 6 = 1 by omega]
        decide
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm_eq : m = 1 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 6 = 2 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm]; omega,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_rev_back he hodd hm1 hm_le ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + (m - 1)),
          ← periodSixLetter_mod_six (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 6 = 2 by omega, show (s₀ + (m - 1) + r) % 6 = 5 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), ← periodSixLetter_mod_six (s₀ + m + 5),
          show (s₀ + m + 5) % 6 = 2 by omega, show (s₀ + (m - 1) + r) % 6 = 5 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m - 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m - 1) + 5),
          show (s₀ + m + r) % 6 = 0 by omega, show (s₀ + (m - 1) + 5) % 6 = 1 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), cutRight_pWord6_add he hm_le,
          ← periodSixLetter_mod_six (s₀ + m + 5), ← periodSixLetter_mod_six (s₀ + m + r),
          show (s₀ + m + 5) % 6 = 3 by omega, show (s₀ + m + r) % 6 = 1 by omega]
        decide
      · rw [cutSub_pWord6_add hm_le]
        exact pWord6_cutSub_antisymm (by omega)
    · have hm_lt : m + 1 + r ≤ N := by
        have hne : m + r ≠ N := by
          intro hEq
          have := he
          rw [isValidEnd6_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 6 = 0 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_add_eq_zero_of_reverse he hodd hm_lt ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + m), ← periodSixLetter_mod_six (s₀ + m + r),
          ht, show (s₀ + m + r) % 6 = 2 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m + 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m + 1) + 5),
          show (s₀ + (m + 1) + 5) % 6 = 5 by omega, show (s₀ + m + r) % 6 = 2 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega),
          ← periodSixLetter_mod_six (s₀ + m + 5),
          show (s₀ + m + 1 + r) % 6 = 3 by omega, show (s₀ + m + 5) % 6 = 4 by omega]
        decide
  dsimp only [w] at hsurv ⊢
  rw [hsurv, Finset.sum_singleton, cutTerm_def,
    cutRight_pWord6_add he (m := 0) (by simpa using hrN),
    cutSub_pWord6_add (m := 0) (by simpa using hrN), add_zero, cutLeft_pWord6_add_zero,
    cutQuot_pWord6_zero hrN, add_zero]
  rcases hs₀ with rfl | rfl | rfl | rfl
  · have hn : periodSixLetter (0 + r) = .neg := by
      rw [← periodSixLetter_mod_six, show (0 + r) % 6 = 3 by omega]; decide
    rw [hn, motivicIterInt_zero_neg, pWord6_negateWord,
      ← pWord6_mod_six a (0 + r) (N - r), show (0 + r) % 6 = 3 by omega]
    simp
  · have hn : periodSixLetter (1 + r) = .neg := by
      rw [← periodSixLetter_mod_six, show (1 + r) % 6 = 4 by omega]; decide
    rw [hn, motivicIterInt_zero_neg, pWord6_negateWord,
      ← pWord6_mod_six a (1 + r) (N - r), show (1 + r) % 6 = 4 by omega]
    simp
  · have hp : periodSixLetter (3 + r) = .pos := by
      rw [← periodSixLetter_mod_six, show (3 + r) % 6 = 0 by omega]; decide
    rw [hp, ← pWord6_mod_six a (3 + r) (N - r), show (3 + r) % 6 = 0 by omega]
    simp
  · have hp : periodSixLetter (4 + r) = .pos := by
      rw [← periodSixLetter_mod_six, show (4 + r) % 6 = 1 by omega]; decide
    rw [hp, ← pWord6_mod_six a (4 + r) (N - r), show (4 + r) % 6 = 1 by omega]
    simp

/-- Exact cut sum on `pWord6 a s₀ N` when $r \equiv 1 \pmod{6}$. -/
theorem pWord6_cutSum_mod_one {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hrN : r ≤ N) (hr1 : r % 6 = 1) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) =
      if (s₀ + N) % 6 = 1 then
        motivicProjLie r (motivicIterInt .zero (pWord6 0 0 r) .pos) ⊗ₜ[ℚ]
          motivicIterInt .zero (pWord6 a s₀ (N - r)) .pos
      else 0 := by
  set w := pWord6 a s₀ N
  have hlen : w.length = a + N := length_pWord6 a s₀ N
  let S : Finset ℕ := if (s₀ + N) % 6 = 1 then {N - r} else ∅
  have hS : ∀ m ∈ S, m < N + 1 - r := by
    intro m hm
    dsimp only [S] at hm
    split_ifs at hm with h1
    · rw [Finset.mem_singleton.mp hm]; omega
    · simp at hm
  let τ : ℕ → ℕ := fun m ↦
    let t := (s₀ + m) % 6
    if t = 0 ∨ t = 3 then m + 1 else m - 1
  have hsurv : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      ∑ m ∈ S, cutTerm r .zero w .pos (a + m) := by
    refine sum_range_eq_sum_survivors (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m))
      S hS τ ?_
    intro m hm hmS
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    rcases mod_six_split (s₀ + m) with ht | ht | ht | ht | ht | ht
    · have hne : m ≠ N - r := by
        intro hEq
        apply hmS
        have h1 : (s₀ + N) % 6 = 1 := by
          rw [show s₀ + N = s₀ + m + r by omega]; omega
        simp [S, h1, hEq]
      have hm_lt : m + 1 + r ≤ N := by omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 6 = 1 by omega]
      have hnS : m + 1 ∉ S := by
        intro hmem
        dsimp only [S] at hmem
        split_ifs at hmem with h1
        · rw [Finset.mem_singleton] at hmem
          omega
        · simp at hmem
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_add_eq_zero_of_reverse he hodd hm_lt ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + m), ← periodSixLetter_mod_six (s₀ + m + r),
          ht, show (s₀ + m + r) % 6 = 1 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m + 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m + 1) + 5),
          show (s₀ + (m + 1) + 5) % 6 = 0 by omega, show (s₀ + m + r) % 6 = 1 by omega]
        decide
      · rw [cutLeft_pWord6_add (by omega : m ≤ N)]
        split_ifs with hm0
        · rw [show (s₀ + m + 1 + r) % 6 = 2 by omega]
          decide
        · rw [show (s₀ + m + 1 + r) % 6 = 2 by omega,
            ← periodSixLetter_mod_six (s₀ + m + 5), show (s₀ + m + 5) % 6 = 5 by omega]
          decide
    · rcases eq_or_ne m 0 with rfl | hm1
      · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
        dsimp only [w]
        rw [cutRight_pWord6_add he (m := 0) hm_le, add_zero, cutLeft_pWord6_add_zero,
          ← periodSixLetter_mod_six (s₀ + 0 + r), show (s₀ + 0 + r) % 6 = 2 by omega]
        decide
      · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm1
        have hτm : τ m = m - 1 := by simp [τ, ht]
        have hτm' : τ (m - 1) = m := by
          simp [τ, show (s₀ + (m - 1)) % 6 = 0 by omega]; omega
        have hnS : m - 1 ∉ S := by
          intro hmem
          dsimp only [S] at hmem
          split_ifs at hmem with h1
          · rw [Finset.mem_singleton] at hmem; omega
          · simp at hmem
        refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
          by rw [hτm]; exact hτm', ?_⟩
        rw [hτm]
        refine pWord6_cutTerm_rev_back he hodd hm_pos hm_le ?_ ?_ ?_ (by omega)
        · rw [← periodSixLetter_mod_six (s₀ + (m - 1)),
            ← periodSixLetter_mod_six (s₀ + (m - 1) + r),
            show (s₀ + (m - 1)) % 6 = 0 by omega, show (s₀ + (m - 1) + r) % 6 = 1 by omega]
          decide
        · rw [cutLeft_pWord6_add_of_pos hm_pos (by omega), ← periodSixLetter_mod_six (s₀ + m + 5),
            show (s₀ + m + 5) % 6 = 0 by omega, show (s₀ + (m - 1) + r) % 6 = 1 by omega]
          decide
        · rw [cutLeft_pWord6_add (by omega : m - 1 ≤ N)]
          split_ifs with hm0
          · rw [show (s₀ + m + r) % 6 = 2 by omega]
            decide
          · rw [show (s₀ + m + r) % 6 = 2 by omega,
              ← periodSixLetter_mod_six (s₀ + (m - 1) + 5),
              show (s₀ + (m - 1) + 5) % 6 = 5 by omega]
            decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), cutRight_pWord6_add he hm_le,
          ← periodSixLetter_mod_six (s₀ + m + 5), ← periodSixLetter_mod_six (s₀ + m + r),
          show (s₀ + m + 5) % 6 = 1 by omega, show (s₀ + m + r) % 6 = 3 by omega]
        decide
      · rw [cutSub_pWord6_add hm_le]
        exact pWord6_cutSub_antisymm (by omega)
    · have hm_lt : m + 1 + r ≤ N := by
        have hne : m + r ≠ N := by
          intro hEq
          have := he
          rw [isValidEnd6_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 6 = 4 by omega]
      have hnS : m + 1 ∉ S := by
        intro hmem
        dsimp only [S] at hmem
        split_ifs at hmem with h1
        · rw [Finset.mem_singleton] at hmem; omega
        · simp at hmem
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord6_cutTerm_add_eq_zero_of_reverse he hodd hm_lt ?_ ?_ ?_ (by omega)
      · rw [← periodSixLetter_mod_six (s₀ + m), ← periodSixLetter_mod_six (s₀ + m + r),
          ht, show (s₀ + m + r) % 6 = 4 by omega]
        decide
      · rw [cutLeft_pWord6_add_of_pos (by omega : 1 ≤ m + 1) (by omega),
          ← periodSixLetter_mod_six (s₀ + (m + 1) + 5),
          show (s₀ + (m + 1) + 5) % 6 = 3 by omega, show (s₀ + m + r) % 6 = 4 by omega]
        decide
      · rw [cutLeft_pWord6_add (by omega : m ≤ N)]
        split_ifs with hm0
        · rw [show (s₀ + m + 1 + r) % 6 = 5 by omega]
          decide
        · rw [show (s₀ + m + 1 + r) % 6 = 5 by omega,
            ← periodSixLetter_mod_six (s₀ + m + 5), show (s₀ + m + 5) % 6 = 2 by omega]
          decide
    · rcases eq_or_ne m 0 with rfl | hm1
      · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
        dsimp only [w]
        rw [cutRight_pWord6_add he (m := 0) hm_le, add_zero, cutLeft_pWord6_add_zero,
          ← periodSixLetter_mod_six (s₀ + 0 + r), show (s₀ + 0 + r) % 6 = 5 by omega]
        decide
      · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm1
        have hτm : τ m = m - 1 := by simp [τ, ht]
        have hτm' : τ (m - 1) = m := by
          simp [τ, show (s₀ + (m - 1)) % 6 = 3 by omega]; omega
        have hnS : m - 1 ∉ S := by
          intro hmem
          dsimp only [S] at hmem
          split_ifs at hmem with h1
          · rw [Finset.mem_singleton] at hmem; omega
          · simp at hmem
        refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
          by rw [hτm]; exact hτm', ?_⟩
        rw [hτm]
        refine pWord6_cutTerm_rev_back he hodd hm_pos hm_le ?_ ?_ ?_ (by omega)
        · rw [← periodSixLetter_mod_six (s₀ + (m - 1)),
            ← periodSixLetter_mod_six (s₀ + (m - 1) + r),
            show (s₀ + (m - 1)) % 6 = 3 by omega, show (s₀ + (m - 1) + r) % 6 = 4 by omega]
          decide
        · rw [cutLeft_pWord6_add_of_pos hm_pos (by omega), ← periodSixLetter_mod_six (s₀ + m + 5),
            show (s₀ + m + 5) % 6 = 3 by omega, show (s₀ + (m - 1) + r) % 6 = 4 by omega]
          decide
        · rw [cutLeft_pWord6_add (by omega : m - 1 ≤ N)]
          split_ifs with hm0
          · rw [show (s₀ + m + r) % 6 = 5 by omega]
            decide
          · rw [show (s₀ + m + r) % 6 = 5 by omega,
              ← periodSixLetter_mod_six (s₀ + (m - 1) + 5),
              show (s₀ + (m - 1) + 5) % 6 = 2 by omega]
            decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutLeft_pWord6_add_of_pos hm1 (by omega), cutRight_pWord6_add he hm_le,
          ← periodSixLetter_mod_six (s₀ + m + 5), ← periodSixLetter_mod_six (s₀ + m + r),
          show (s₀ + m + 5) % 6 = 4 by omega, show (s₀ + m + r) % 6 = 0 by omega]
        decide
      · rw [cutSub_pWord6_add hm_le]
        exact pWord6_cutSub_antisymm (by omega)
  rw [hsurv]
  dsimp only [S]
  split_ifs with h1
  · rw [Finset.sum_singleton, cutTerm_def, cutLeft_pWord6_add (by omega),
      cutRight_pWord6_add he (by omega), cutSub_pWord6_add (by omega), cutQuot_pWord6_end hrN]
    have hl : (if N - r = 0 then LevelTwoLetter.zero
        else periodSixLetter (s₀ + (N - r) + 5)) = .zero := by
      split_ifs
      · rfl
      · rw [← periodSixLetter_mod_six, show (s₀ + (N - r) + 5) % 6 = 5 by omega]
        decide
    have hr' : periodSixLetter (s₀ + (N - r) + r) = .pos := by
      rw [← periodSixLetter_mod_six, show (s₀ + (N - r) + r) % 6 = 1 by omega]
      decide
    rw [hl, hr', ← pWord6_mod_six 0 (s₀ + (N - r)) r, show (s₀ + (N - r)) % 6 = 0 by omega]
  · simp

private lemma pWord6_deriv_mod_five {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr5 : r % 6 = 5)
    (ih : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  rw [pWord6_cutSum_mod_five hs₀ he hodd hrN hr5]
  split_ifs with hs1 hs4
  · subst hs1
    have heL : IsValidEnd6 (1 + r) := by rw [isValidEnd6_iff]; omega
    have heR : IsValidEnd6 (0 + (N - r)) := by rw [isValidEnd6_iff] at he ⊢; omega
    have ihL := ih 0 1 r (by simp [isValidStart6_iff]) heL (by omega)
    have ihR := ih a 0 (N - r) (by simp [isValidStart6_iff]) heR (by omega)
    rw [zero_add] at ihL
    rw [show a + N - r = a + (N - r) by omega]
    exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
  · subst hs4
    have heL : IsValidEnd6 (1 + r) := by rw [isValidEnd6_iff]; omega
    have heR : IsValidEnd6 (3 + (N - r)) := by rw [isValidEnd6_iff] at he ⊢; omega
    have ihL := ih 0 1 r (by simp [isValidStart6_iff]) heL (by omega)
    have ihR := ih a 3 (N - r) (by simp [isValidStart6_iff]) heR (by omega)
    rw [zero_add] at ihL
    rw [show a + N - r = a + (N - r) by omega]
    exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
  · exact Submodule.zero_mem _

private lemma pWord6_deriv_mod_three {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr3 : r % 6 = 3)
    (ih : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  rw [pWord6_cutSum_mod_three hs₀ he hodd hrN hr3]
  have ihL : IsUnramified r
      (motivicIterInt .zero (pWord6 0 (if s₀ = 0 ∨ s₀ = 3 then 3 else 4) r) .pos) := by
    rcases hs₀ with rfl | rfl | rfl | rfl
    · simpa using ih 0 3 r (by simp [isValidStart6_iff])
        (by rw [isValidEnd6_iff]; omega) (by omega)
    · simpa using ih 0 4 r (by simp [isValidStart6_iff])
        (by rw [isValidEnd6_iff]; omega) (by omega)
    · simpa using ih 0 3 r (by simp [isValidStart6_iff])
        (by rw [isValidEnd6_iff]; omega) (by omega)
    · simpa using ih 0 4 r (by simp [isValidStart6_iff])
        (by rw [isValidEnd6_iff]; omega) (by omega)
  have hsR : IsValidStart6 ((s₀ + 3) % 6) := isValidStart6_add_three_mod_six hs₀
  have heR : IsValidEnd6 ((s₀ + 3) % 6 + (N - r)) := by
    rw [isValidEnd6_iff] at he ⊢
    rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
  have ihR := ih a ((s₀ + 3) % 6) (N - r) hsR heR (by omega)
  rw [show a + N - r = a + (N - r) by omega]
  exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR

private lemma pWord6_deriv_mod_one {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr1 : r % 6 = 1)
    (ih : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  rw [pWord6_cutSum_mod_one hs₀ he hodd hrN hr1]
  split_ifs with h1
  · have heL : IsValidEnd6 (0 + r) := by rw [isValidEnd6_iff]; omega
    have heR : IsValidEnd6 (s₀ + (N - r)) := by rw [isValidEnd6_iff]; omega
    have ihL := ih 0 0 r (by simp [isValidStart6_iff]) heL (by omega)
    have ihR := ih a s₀ (N - r) hs₀ heR (by omega)
    rw [zero_add] at ihL
    rw [show a + N - r = a + (N - r) by omega]
    exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
  · exact Submodule.zero_mem _

/-- Unified unramifiedness of every valid period-6 integral
$I^{\mathfrak{m}}(0; \mathtt{pWord6}\;a\;s_0\;N; 1)$ by strong induction on weight $w = a + N$. -/
theorem pWord6_isUnramified :
    ∀ (w a s₀ N : ℕ), a + N = w → IsValidStart6 s₀ → IsValidEnd6 (s₀ + N) →
      IsUnramified w (motivicIterInt .zero (pWord6 a s₀ N) .pos) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro a s₀ N haw hs₀ he
    subst haw
    rcases eq_or_ne N 0 with rfl | hN_ne
    · rw [pWord6_zero_right, add_zero]
      rcases eq_or_ne a 0 with rfl | ha_ne
      · rw [List.replicate_zero, motivicIterInt_nil, ← motivicZeta_zero]
        exact isUnramified_motivicZeta 0
      · rw [motivicIterInt_replicate_eq_zero (Nat.pos_of_ne_zero ha_ne)
          LevelTwoLetter.isLevelOne_zero]
        exact isUnramified_zero a
    · have hwt : motivicIterInt .zero (pWord6 a s₀ N) .pos ∈ motivicWeightPiece (a + N) := by
        simpa only [length_pWord6] using motivicIterInt_mem_weightPiece .zero (pWord6 a s₀ N) .pos
      rw [isUnramified_iff_deriv hwt]
      refine ⟨deriv_one_pWord6 hs₀ he, fun r hodd hr ↦ ?_⟩
      have ih' : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
          IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos) :=
        fun a' s₀' N' hs' he' hlt ↦ ih (a' + N') hlt a' s₀' N' rfl hs' he'
      refine pWord6_deriv_sum_split hs₀ he hodd hr ih' fun hrN ↦ ?_
      have hmod6 : r % 6 = 1 ∨ r % 6 = 3 ∨ r % 6 = 5 := by
        have := Nat.odd_iff.mp hodd; omega
      rcases hmod6 with hr1 | hr3 | hr5
      · exact pWord6_deriv_mod_one hs₀ he hodd hr hrN hr1 ih'
      · exact pWord6_deriv_mod_three hs₀ he hodd hr hrN hr3 ih'
      · exact pWord6_deriv_mod_five hs₀ he hodd hr hrN hr5 ih'

end PeriodSixDerivations

section TheoremBarTwoOne

private lemma isUnramified_pWord6_of_eulerWord {a s₀ N : ℕ} {s : List SignedIndex}
    (hs₀ : IsValidStart6 s₀) (he : IsValidEnd6 (s₀ + N))
    (hword : eulerWord a s = pWord6 a s₀ N) (hwt : SignedIndex.weight s = N) :
    IsUnramified (a + SignedIndex.weight s) (motivicEulerSum a s) := by
  rw [hwt, motivicEulerSum_eq_iterInt, hword]
  exact pWord6_isUnramified (a + N) a s₀ N rfl hs₀ he

private lemma isValidEnd6_of_parity (s₀ s₁ c l : ℕ)
    (h0 : (s₀ + c) % 6 = 0 ∨ (s₀ + c) % 6 = 1)
    (h1 : (s₁ + 3 + c) % 6 = 0 ∨ (s₁ + 3 + c) % 6 = 1) :
    IsValidEnd6 ((if Even l then s₀ else s₁) + (3 * l + c)) := by
  rw [isValidEnd6_iff]
  by_cases hl : Even l
  · obtain ⟨m, rfl⟩ := hl
    simp only [Even.add_self, ↓reduceIte]
    rw [show s₀ + (3 * (m + m) + c) = s₀ + c + 6 * m by ring, Nat.add_mul_mod_self_left]
    exact h0
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
    simp only [hl, ↓reduceIte]
    rw [hm, show s₁ + (3 * (2 * m + 1) + c) = s₁ + 3 + c + 6 * m by ring,
      Nat.add_mul_mod_self_left]
    exact h1

private lemma isUnramified_idxBar21_all (a l : ℕ) :
    IsUnramified (a + 3 * l) (motivicEulerSum a (idxBar21 l)) := by
  have hs : IsValidStart6 (if Even l then 1 else 4) := by
    by_cases hl : Even l <;> simp [hl, isValidStart6_iff]
  have he : IsValidEnd6 ((if Even l then 1 else 4) + (3 * l + 0)) :=
    isValidEnd6_of_parity 1 4 0 l (by decide) (by decide)
  rw [add_zero] at he
  have h := isUnramified_pWord6_of_eulerWord hs he (eulerWord_idxBar21 a l) (weight_idxBar21 l)
  rwa [weight_idxBar21] at h

private lemma isUnramified_idxBar21Bar2_all (a l : ℕ) :
    IsUnramified (a + (3 * l + 2)) (motivicEulerSum a (idxBar21Bar2 l)) := by
  have hs : IsValidStart6 (if Even l then 4 else 1) := by
    by_cases hl : Even l <;> simp [hl, isValidStart6_iff]
  have he : IsValidEnd6 ((if Even l then 4 else 1) + (3 * l + 2)) :=
    isValidEnd6_of_parity 4 1 2 l (by decide) (by decide)
  have h := isUnramified_pWord6_of_eulerWord hs he (eulerWord_idxBar21Bar2 a l)
    (weight_idxBar21Bar2 l)
  rwa [weight_idxBar21Bar2] at h

private lemma isUnramified_idxOneBar2_all (a l : ℕ) :
    IsUnramified (a + 3 * l) (motivicEulerSum a (idxOneBar2 l)) := by
  have hs : IsValidStart6 (if Even l then 0 else 3) := by
    by_cases hl : Even l <;> simp [hl, isValidStart6_iff]
  have he : IsValidEnd6 ((if Even l then 0 else 3) + (3 * l + 0)) :=
    isValidEnd6_of_parity 0 3 0 l (by decide) (by decide)
  rw [add_zero] at he
  have h := isUnramified_pWord6_of_eulerWord hs he (eulerWord_idxOneBar2 a l) (weight_idxOneBar2 l)
  rwa [weight_idxOneBar2] at h

private lemma isUnramified_idxOneBar2One_all (a l : ℕ) :
    IsUnramified (a + (3 * l + 1)) (motivicEulerSum a (idxOneBar2One l)) := by
  have hs : IsValidStart6 (if Even l then 0 else 3) := by
    by_cases hl : Even l <;> simp [hl, isValidStart6_iff]
  have he : IsValidEnd6 ((if Even l then 0 else 3) + (3 * l + 1)) :=
    isValidEnd6_of_parity 0 3 1 l (by decide) (by decide)
  have h := isUnramified_pWord6_of_eulerWord hs he (eulerWord_idxOneBar2One a l)
    (weight_idxOneBar2One l)
  rwa [weight_idxOneBar2One] at h

/-- For all integers $a, \ell \ge 0$, the four motivic Euler sum families
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 1\}_\ell)$,
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 1\}_\ell, \overline{2})$,
$\zeta_a^{\mathfrak{m}}(\{1, \overline{2}\}_\ell)$, and
$\zeta_a^{\mathfrak{m}}(\{1, \overline{2}\}_\ell, 1)$
are all unramified. -/
theorem thm_bar21Motivic (a l : ℕ) :
    IsUnramified (a + 3 * l) (motivicEulerSum a (idxBar21 l)) ∧
      IsUnramified (a + 3 * l + 2) (motivicEulerSum a (idxBar21Bar2 l)) ∧
      IsUnramified (a + 3 * l) (motivicEulerSum a (idxOneBar2 l)) ∧
      IsUnramified (a + 3 * l + 1) (motivicEulerSum a (idxOneBar2One l)) :=
  ⟨isUnramified_idxBar21_all a l,
    by simpa only [add_assoc] using isUnramified_idxBar21Bar2_all a l,
    isUnramified_idxOneBar2_all a l,
    by simpa only [add_assoc] using isUnramified_idxOneBar2One_all a l⟩

end TheoremBarTwoOne

end Papers.arxiv_2309_06925
