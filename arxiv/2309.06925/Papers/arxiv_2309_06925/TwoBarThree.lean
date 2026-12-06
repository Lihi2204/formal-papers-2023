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

public import Papers.arxiv_2309_06925.TwoBarThreeBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Subsections 3.3--3.8 & Section 4: Unramifiedness of $\{\overline{2}, 3\}_\ell$ Families

This module completes the proofs of Lemma 3.1 (`lem:2bar3Motivic`), Lemma 4.1
(`lem_2bar3_depth_le_three`), and Theorem 1.1 (`thm:2bar3Motivic`) of Ce Xu and Jianqiang Zhao,
*On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.pWord_deriv_mod_five`,
  `Papers.arxiv_2309_06925.pWord_deriv_mod_seven`,
  `Papers.arxiv_2309_06925.pWord_deriv_mod_three`: coaction stability of `pWord a s₀ N` for odd
  $r \equiv 5, 7, 3 \pmod{10}$.
- `Papers.arxiv_2309_06925.pWord_isUnramified`: strong-induction proof on weight $w = a + N$
  that every valid period-10 motivic iterated integral is unramified.
- `Papers.arxiv_2309_06925.lem_2bar3Motivic`: unramifiedness of the eight families at
  $a \in \{0, 1\}$ for all $\ell \in \mathbb{N}$.
- `Papers.arxiv_2309_06925.lem_2bar3_depth_le_three`: unramifiedness of the five depth-$\le 3$
  base families for all $a \in \mathbb{N}$.
- `Papers.arxiv_2309_06925.thm_2bar3Motivic`: unramifiedness of
  $\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell)$,
  $\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell, \overline{2})$,
  $\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell)$, and
  $\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell, 3)$ for all $a, \ell \in \mathbb{N}$.

## Source correspondence

Corresponds to Section 1, Subsections 3.3--3.8, and Section 4 of
`main.tex` (`arXiv:2309.06925v1`):
- Theorem 1.1 (`\label{thm:2bar3Motivic}`): `thm_2bar3Motivic`
- Lemma 3.1 (`\label{lem:2bar3Motivic}`): `lem_2bar3Motivic`
- Subsections 3.4--3.8 (`\label{subsec:2bar3caser=3}`, `\label{subsec:2bar3caser=5}`,
  `\label{subsec:2bar3caser=7}`, `\label{subsec:bar23bar2}`): `pWord_deriv_mod_three`,
  `pWord_deriv_mod_five`, `pWord_deriv_mod_seven`, `pWord_isUnramified`
- Section 4 (`\label{sec:proofOfThm:2bar3Motivic}`), Lemma 4.1 (`main.tex:1485`):
  `lem_2bar3_depth_le_three`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section PeriodTenDerivations

private lemma pWord_cutTerm_add_eq_zero_of_reverse {a s₀ N r m k : ℕ}
    (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hm : m + k + r ≤ N)
    (hquot : ∀ j < k, periodTenLetter (s₀ + m + j) = periodTenLetter (s₀ + m + j + r))
    (hl : periodTenLetter ((s₀ + m + k + 9) % 10) = periodTenLetter ((s₀ + m + r) % 10))
    (hr' : periodTenLetter ((s₀ + m + k + r) % 10) = periodTenLetter ((s₀ + m + 9) % 10))
    (hsub : (2 * s₀ + m + (m + k) + r) % 10 = 4) :
    cutTerm r .zero (pWord a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord a s₀ N) .pos (a + (m + k)) = 0 := by
  refine cutTerm_add_eq_zero_of_reverse hodd (by rw [length_pWord]; omega) ?_ ?_ ?_ ?_
  · rw [show a + (m + k) = a + m + k by omega]
    exact cutQuot_pWord_add_step hm hquot
  · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
      ← periodTenLetter_mod_ten (s₀ + (m + k) + 9), ← periodTenLetter_mod_ten (s₀ + m + r)]
    simpa [add_assoc] using hl
  · rw [cutRight_pWord_add he hm, cutLeft_pWord_add hs₀ (by omega),
      ← periodTenLetter_mod_ten (s₀ + (m + k) + r), ← periodTenLetter_mod_ten (s₀ + m + 9)]
    simpa [add_assoc] using hr'
  · rw [cutSub_pWord_add (m := m + k) (by omega), cutSub_pWord_add (m := m) (by omega)]
    exact pWord_cutSub_reverse hsub

private lemma pWord_cutTerm_add_eq_zero_of_negate_reverse {a s₀ N r m k : ℕ}
    (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hm : m + k + r ≤ N)
    (hquot : ∀ j < k, periodTenLetter (s₀ + m + j) = periodTenLetter (s₀ + m + j + r))
    (hl : periodTenLetter ((s₀ + m + k + 9) % 10) =
      (periodTenLetter ((s₀ + m + r) % 10)).negate)
    (hr' : periodTenLetter ((s₀ + m + k + r) % 10) =
      (periodTenLetter ((s₀ + m + 9) % 10)).negate)
    (hsub : (2 * s₀ + m + (m + k) + r) % 10 = 9) :
    cutTerm r .zero (pWord a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord a s₀ N) .pos (a + (m + k)) = 0 := by
  refine cutTerm_add_eq_zero_of_negate_reverse hodd (by rw [length_pWord]; omega) ?_ ?_ ?_ ?_
  · rw [show a + (m + k) = a + m + k by omega]
    exact cutQuot_pWord_add_step hm hquot
  · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
      ← periodTenLetter_mod_ten (s₀ + (m + k) + 9), ← periodTenLetter_mod_ten (s₀ + m + r)]
    simpa [add_assoc] using hl
  · rw [cutRight_pWord_add he hm, cutLeft_pWord_add hs₀ (by omega),
      ← periodTenLetter_mod_ten (s₀ + (m + k) + r), ← periodTenLetter_mod_ten (s₀ + m + 9)]
    simpa [add_assoc] using hr'
  · rw [cutSub_pWord_add (m := m + k) (by omega), cutSub_pWord_add (m := m) (by omega)]
    exact pWord_cutSub_negate_reverse hsub

private lemma pWord_cutTerm_rev_back {a s₀ N r m k : ℕ}
    (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N)) (hodd : Odd r)
    (hk : k ≤ m) (hm : m + r ≤ N)
    (hquot : ∀ j < k, periodTenLetter (s₀ + (m - k) + j) =
      periodTenLetter (s₀ + (m - k) + j + r))
    (hl : periodTenLetter ((s₀ + m + 9) % 10) = periodTenLetter ((s₀ + (m - k) + r) % 10))
    (hr' : periodTenLetter ((s₀ + m + r) % 10) = periodTenLetter ((s₀ + (m - k) + 9) % 10))
    (hsub : (2 * s₀ + (m - k) + m + r) % 10 = 4) :
    cutTerm r .zero (pWord a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord a s₀ N) .pos (a + (m - k)) = 0 := by
  rw [add_comm]
  have hmk : m - k + k = m := Nat.sub_add_cancel hk
  have h := pWord_cutTerm_add_eq_zero_of_reverse (a := a) (s₀ := s₀) (N := N) (r := r)
    (m := m - k) (k := k) hs₀ he hodd (by omega) hquot
    (by rw [show s₀ + (m - k) + k + 9 = s₀ + m + 9 by omega]; exact hl)
    (by rw [show s₀ + (m - k) + k + r = s₀ + m + r by omega]; exact hr')
    (by simpa [hmk] using hsub)
  simpa [hmk] using h

private lemma pWord_cutTerm_neg_rev_back {a s₀ N r m k : ℕ}
    (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N)) (hodd : Odd r)
    (hk : k ≤ m) (hm : m + r ≤ N)
    (hquot : ∀ j < k, periodTenLetter (s₀ + (m - k) + j) =
      periodTenLetter (s₀ + (m - k) + j + r))
    (hl : periodTenLetter ((s₀ + m + 9) % 10) =
      (periodTenLetter ((s₀ + (m - k) + r) % 10)).negate)
    (hr' : periodTenLetter ((s₀ + m + r) % 10) =
      (periodTenLetter ((s₀ + (m - k) + 9) % 10)).negate)
    (hsub : (2 * s₀ + (m - k) + m + r) % 10 = 9) :
    cutTerm r .zero (pWord a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord a s₀ N) .pos (a + (m - k)) = 0 := by
  rw [add_comm]
  have hmk : m - k + k = m := Nat.sub_add_cancel hk
  have h := pWord_cutTerm_add_eq_zero_of_negate_reverse (a := a) (s₀ := s₀) (N := N) (r := r)
    (m := m - k) (k := k) hs₀ he hodd (by omega) hquot
    (by rw [show s₀ + (m - k) + k + 9 = s₀ + m + 9 by omega]; exact hl)
    (by rw [show s₀ + (m - k) + k + r = s₀ + m + r by omega]; exact hr')
    (by simpa [hmk] using hsub)
  simpa [hmk] using h

private lemma mod_ten_split (n : ℕ) :
    n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by
  omega

/-- Coaction stability of `pWord a s₀ N` at odd cut length $r \equiv 5 \pmod{10}$: the interior
Goncharov cut sum lies in the unramified tensor subspace under the weight-induction hypothesis. -/
theorem pWord_deriv_mod_five {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr5 : r % 10 = 5)
    (ih : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  set w := pWord a s₀ N
  have hlen : w.length = a + N := length_pWord a s₀ N
  let τ : ℕ → ℕ := fun m ↦
    let t := (s₀ + m) % 10
    if t = 1 ∨ t = 6 then m + 2
    else if t = 4 ∨ t = 9 then m + 1
    else if t = 3 ∨ t = 8 then m - 2
    else m - 1
  have hsurv : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      ∑ m ∈ ({0} : Finset ℕ), cutTerm r .zero w .pos (a + m) := by
    refine sum_range_eq_sum_survivors (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m))
      {0} (fun m hm ↦ by rw [Finset.mem_singleton] at hm; subst hm; omega) τ ?_
    intro m hm hm0
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by simpa using hm0)
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    rcases mod_ten_split (s₀ + m) with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
    · have hm'1 : m - 1 ≠ 0 := by
        intro h0
        have hm_eq : m = 1 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 9 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm, hm'1],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 9 by omega, show (s₀ + (m - 1) + r) % 10 = 4 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 9 by omega, show (s₀ + (m - 1) + r) % 10 = 4 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 5 by omega, show (s₀ + (m - 1) + 9) % 10 = 8 by omega]
        decide
    · have hm_lt : m + 2 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        have h2 : m + 1 + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + 1 + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 2 := by simp [τ, ht]
      have hτm' : τ (m + 2) = m := by
        simp [τ, show (s₀ + (m + 2)) % 10 = 3 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_negate_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_)
        ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + m),
            ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 6 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 1),
            ← periodTenLetter_mod_ten (s₀ + m + 1 + r),
            show (s₀ + m + 1) % 10 = 2 by omega, show (s₀ + m + 1 + r) % 10 = 7 by omega]
          decide
      · rw [show (s₀ + m + 2 + 9) % 10 = 2 by omega, show (s₀ + m + r) % 10 = 6 by omega]
        decide
      · rw [show (s₀ + m + 2 + r) % 10 = 8 by omega, show (s₀ + m + 9) % 10 = 0 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 1 by omega, show (s₀ + m + r) % 10 = 7 by omega]
      decide
    · have hm2 : 2 ≤ m := by
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · exfalso; rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · exact hgt
      have hm'1 : m - 2 ≠ 0 := by
        intro h0
        have hm_eq : m = 2 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 2 := by simp [τ, ht]
      have hτm' : τ (m - 2) = m := by
        simp [τ, show (s₀ + (m - 2)) % 10 = 1 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm, hm'1],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_neg_rev_back hs₀ he hodd hm2 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 2)),
            ← periodTenLetter_mod_ten (s₀ + (m - 2) + r),
            show (s₀ + (m - 2)) % 10 = 1 by omega, show (s₀ + (m - 2) + r) % 10 = 6 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 2) + 1),
            ← periodTenLetter_mod_ten (s₀ + (m - 2) + 1 + r),
            show (s₀ + (m - 2) + 1) % 10 = 2 by omega,
            show (s₀ + (m - 2) + 1 + r) % 10 = 7 by omega]
          decide
      · rw [show (s₀ + m + 9) % 10 = 2 by omega, show (s₀ + (m - 2) + r) % 10 = 6 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 8 by omega, show (s₀ + (m - 2) + 9) % 10 = 0 by omega]
        decide
    · have hm_lt : m + 1 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by
        simp [τ, show (s₀ + (m + 1)) % 10 = 5 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 9 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 4 by omega, show (s₀ + m + r) % 10 = 9 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 0 by omega, show (s₀ + m + 9) % 10 = 3 by omega]
        decide
    · have hm'1 : m - 1 ≠ 0 := by
        intro h0
        have hm_eq : m = 1 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 4 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm, hm'1],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 4 by omega, show (s₀ + (m - 1) + r) % 10 = 9 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 4 by omega, show (s₀ + (m - 1) + r) % 10 = 9 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 0 by omega, show (s₀ + (m - 1) + 9) % 10 = 3 by omega]
        decide
    · have hm_lt : m + 2 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        have h2 : m + 1 + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + 1 + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 2 := by simp [τ, ht]
      have hτm' : τ (m + 2) = m := by
        simp [τ, show (s₀ + (m + 2)) % 10 = 8 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_negate_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_)
        ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + m),
            ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 1 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 1),
            ← periodTenLetter_mod_ten (s₀ + m + 1 + r),
            show (s₀ + m + 1) % 10 = 7 by omega, show (s₀ + m + 1 + r) % 10 = 2 by omega]
          decide
      · rw [show (s₀ + m + 2 + 9) % 10 = 7 by omega, show (s₀ + m + r) % 10 = 1 by omega]
        decide
      · rw [show (s₀ + m + 2 + r) % 10 = 3 by omega, show (s₀ + m + 9) % 10 = 5 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 6 by omega, show (s₀ + m + r) % 10 = 2 by omega]
      decide
    · have hm2 : 2 ≤ m := by
        rcases eq_or_lt_of_le hm1 with rfl | hgt
        · exfalso; rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · exact hgt
      have hm'1 : m - 2 ≠ 0 := by
        intro h0
        have hm_eq : m = 2 := by omega
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 2 := by simp [τ, ht]
      have hτm' : τ (m - 2) = m := by
        simp [τ, show (s₀ + (m - 2)) % 10 = 6 by omega]; omega
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm, hm'1],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_neg_rev_back hs₀ he hodd hm2 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 2)),
            ← periodTenLetter_mod_ten (s₀ + (m - 2) + r),
            show (s₀ + (m - 2)) % 10 = 6 by omega, show (s₀ + (m - 2) + r) % 10 = 1 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 2) + 1),
            ← periodTenLetter_mod_ten (s₀ + (m - 2) + 1 + r),
            show (s₀ + (m - 2) + 1) % 10 = 7 by omega,
            show (s₀ + (m - 2) + 1 + r) % 10 = 2 by omega]
          decide
      · rw [show (s₀ + m + 9) % 10 = 7 by omega, show (s₀ + (m - 2) + r) % 10 = 1 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 3 by omega, show (s₀ + (m - 2) + 9) % 10 = 5 by omega]
        decide
    · have hm_lt : m + 1 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by
        simp [τ, show (s₀ + (m + 1)) % 10 = 0 by omega]
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by simp [hτm],
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 4 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 9 by omega, show (s₀ + m + r) % 10 = 4 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 5 by omega, show (s₀ + m + 9) % 10 = 8 by omega]
        decide
  rw [hsurv, Finset.sum_singleton, cutTerm_def, cutLeft_pWord_of_le (by omega),
    cutRight_pWord_add he (m := 0) (by omega), cutSub_pWord_add (m := 0) (by omega)]
  simp only [add_zero]
  rw [cutQuot_pWord_zero hrN, ← pWord_mod_ten a (s₀ + r) (N - r)]
  have hs' : IsValidStart ((s₀ + r) % 10) := by
    rcases hs₀ with rfl | rfl | rfl | rfl <;> simp [isValidStart_iff] <;> omega
  have he' : IsValidEnd ((s₀ + r) % 10 + (N - r)) := by
    rw [isValidEnd_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show s₀ + r + (N - r) = s₀ + N by omega]
    exact he
  have ihR := ih a ((s₀ + r) % 10) (N - r) hs' he' (by omega)
  have ihL : IsUnramified r
      (motivicIterInt .zero (pWord 0 s₀ r) (periodTenLetter (s₀ + r))) := by
    rw [← periodTenLetter_mod_ten (s₀ + r)]
    rcases hs₀ with rfl | rfl | rfl | rfl
    · rw [show (0 + r) % 10 = 5 by omega]
      change IsUnramified r (motivicIterInt .zero (pWord 0 0 r) .neg)
      rw [motivicIterInt_zero_neg, pWord_negateWord, show (0 + 5 : ℕ) = 5 by rfl]
      simpa only [zero_add] using
        ih 0 5 r (by simp [isValidStart_iff]) (by simp [isValidEnd_iff]; omega) (by omega)
    · rw [show (3 + r) % 10 = 8 by omega]
      change IsUnramified r (motivicIterInt .zero (pWord 0 3 r) .neg)
      rw [motivicIterInt_zero_neg, pWord_negateWord, show (3 + 5 : ℕ) = 8 by rfl]
      simpa only [zero_add] using
        ih 0 8 r (by simp [isValidStart_iff]) (by simp [isValidEnd_iff]; omega) (by omega)
    · rw [show (5 + r) % 10 = 0 by omega]
      change IsUnramified r (motivicIterInt .zero (pWord 0 5 r) .pos)
      simpa only [zero_add] using
        ih 0 5 r (by simp [isValidStart_iff]) (by simp [isValidEnd_iff]; omega) (by omega)
    · rw [show (8 + r) % 10 = 3 by omega]
      change IsUnramified r (motivicIterInt .zero (pWord 0 8 r) .pos)
      simpa only [zero_add] using
        ih 0 8 r (by simp [isValidStart_iff]) (by simp [isValidEnd_iff]; omega) (by omega)
  rw [show a + N - r = a + (N - r) by omega]
  exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR

/-- Coaction stability of `pWord a s₀ N` at odd cut length $r \equiv 7 \pmod{10}$: the interior
Goncharov cut sum lies in the unramified tensor subspace under the weight-induction hypothesis. -/
theorem pWord_deriv_mod_seven {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr7 : r % 10 = 7)
    (ih : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  set w := pWord a s₀ N
  have hlen : w.length = a + N := length_pWord a s₀ N
  let S : Finset ℕ := if (s₀ + N) % 10 = 0 then {N - r} else ∅
  let τ : ℕ → ℕ := fun m ↦
    let t := (s₀ + m) % 10
    if t = 3 ∨ t = 8 then m + 1 else m - 1
  have hS : ∀ m ∈ S, m < N + 1 - r := by
    intro m hm
    dsimp only [S] at hm
    split_ifs at hm with h0
    · rw [Finset.mem_singleton] at hm; subst hm; omega
    · simp at hm
  have hsurv : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      ∑ m ∈ S, cutTerm r .zero w .pos (a + m) := by
    refine sum_range_eq_sum_survivors (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m))
      S hS τ ?_
    intro m hm hmS
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    rcases mod_ten_split (s₀ + m) with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 9 by omega, show (s₀ + m + r) % 10 = 7 by omega]
      decide
    · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
          ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
          show (s₀ + m + r) % 10 = 8 by omega, show (s₀ + m + 9) % 10 = 0 by omega]
        decide
      · rw [cutSub_pWord_add hm_le]
        exact pWord_cutSub_antisymm (by omega)
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 1 by omega, show (s₀ + m + r) % 10 = 9 by omega]
      decide
    · have hne : m ≠ N - r := by
        intro hEq
        have h0 : (s₀ + N) % 10 = 0 := by omega
        apply hmS
        simp [S, h0, hEq]
      have hm_lt : m + 1 + r ≤ N := by omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by
        simp [τ, show (s₀ + (m + 1)) % 10 = 4 by omega]
      have hnS : m + 1 ∉ S := by
        dsimp only [S]
        split_ifs with h0
        · simp only [Finset.mem_singleton]
          omega
        · simp
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 0 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 3 by omega, show (s₀ + m + r) % 10 = 0 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 1 by omega, show (s₀ + m + 9) % 10 = 2 by omega]
        decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 3 by omega]; omega
      have hnS : m - 1 ∉ S := by
        dsimp only [S]
        split_ifs with h0
        · simp only [Finset.mem_singleton]
          omega
        · simp
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 3 by omega, show (s₀ + (m - 1) + r) % 10 = 0 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 3 by omega, show (s₀ + (m - 1) + r) % 10 = 0 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 1 by omega, show (s₀ + (m - 1) + 9) % 10 = 2 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 4 by omega, show (s₀ + m + r) % 10 = 2 by omega]
      decide
    · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
      · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
          ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
          show (s₀ + m + r) % 10 = 3 by omega, show (s₀ + m + 9) % 10 = 5 by omega]
        decide
      · rw [cutSub_pWord_add hm_le]
        exact pWord_cutSub_antisymm (by omega)
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 6 by omega, show (s₀ + m + r) % 10 = 4 by omega]
      decide
    · have hm_lt : m + 1 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by
        simp [τ, show (s₀ + (m + 1)) % 10 = 9 by omega]
      have hnS : m + 1 ∉ S := by
        dsimp only [S]
        split_ifs with h0
        · simp only [Finset.mem_singleton]
          omega
        · simp
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 5 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 8 by omega, show (s₀ + m + r) % 10 = 5 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 6 by omega, show (s₀ + m + 9) % 10 = 7 by omega]
        decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 8 by omega]; omega
      have hnS : m - 1 ∉ S := by
        dsimp only [S]
        split_ifs with h0
        · simp only [Finset.mem_singleton]
          omega
        · simp
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 8 by omega, show (s₀ + (m - 1) + r) % 10 = 5 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 8 by omega, show (s₀ + (m - 1) + r) % 10 = 5 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 6 by omega, show (s₀ + (m - 1) + 9) % 10 = 7 by omega]
        decide
  rw [hsurv]
  dsimp only [S]
  split_ifs with h0
  · rw [Finset.sum_singleton, cutTerm_def, cutLeft_pWord_add hs₀ (by omega),
      cutRight_pWord_add he (by omega), cutSub_pWord_add (by omega), cutQuot_pWord_end hrN,
      ← periodTenLetter_mod_ten (s₀ + (N - r) + 9), ← periodTenLetter_mod_ten (s₀ + (N - r) + r),
      show (s₀ + (N - r) + 9) % 10 = 2 by omega, show (s₀ + (N - r) + r) % 10 = 0 by omega,
      ← pWord_mod_ten 0 (s₀ + (N - r)) r, show (s₀ + (N - r)) % 10 = 3 by omega]
    have hzero : periodTenLetter 2 = .zero := rfl
    have hpos : periodTenLetter 0 = .pos := rfl
    rw [hzero, hpos]
    have ihL := ih 0 3 r (by simp [isValidStart_iff]) (by simp [isValidEnd_iff]; omega) (by omega)
    have ihR := ih a s₀ (N - r) hs₀ (by simp [isValidEnd_iff]; omega) (by omega)
    rw [zero_add] at ihL
    rw [show a + N - r = a + (N - r) by omega]
    exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
  · rw [Finset.sum_empty]
    exact Submodule.zero_mem _

private lemma cutQuot_pWord_add_two {a s₀ N r : ℕ} (hr3 : r % 10 = 3) (hN : r + 2 ≤ N)
    (hs₀ : s₀ = 0 ∨ s₀ = 5) :
    cutQuot (pWord a s₀ N) r (a + 2) = pWord a (s₀ + 3) (N - r) := by
  rw [cutQuot_def]
  apply List.ext_getElem
  · rw [List.length_append, List.length_take, List.length_drop, length_pWord, length_pWord]; omega
  · intro i hi1 _
    have hi : i < a + (N - r) := by
      rw [List.length_append, List.length_take, List.length_drop, length_pWord] at hi1; omega
    have htake_len : ((pWord a s₀ N).take (a + 2)).length = a + 2 := by
      rw [List.length_take, length_pWord]; omega
    by_cases hia : i < a
    · rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take,
        pWord_getElem_lt hia, pWord_getElem_lt hia]
    · have hge : a ≤ i := Nat.le_of_not_lt hia
      by_cases hi2 : i < a + 2
      · rw [List.getElem_append_left (by rw [htake_len]; exact hi2), List.getElem_take,
          pWord_getElem_ge hge (by omega), pWord_getElem_ge hge hi,
          ← periodTenLetter_mod_ten (s₀ + (i - a)),
          ← periodTenLetter_mod_ten (s₀ + 3 + (i - a))]
        rcases hs₀ with rfl | rfl <;> rcases (by omega : i - a = 0 ∨ i - a = 1) with h0 | h0 <;>
          simp [h0, periodTenLetter_def]
      · have hge2 : a + 2 ≤ i := Nat.le_of_not_lt hi2
        rw [List.getElem_append_right (by rw [htake_len]; exact hge2), List.getElem_drop]
        have hidx : (pWord a s₀ N)[a + 2 + r + (i - ((pWord a s₀ N).take (a + 2)).length)]'(by
            rw [length_pWord]; omega) =
            (pWord a s₀ N)[a + 2 + r + (i - (a + 2))]'(by rw [length_pWord]; omega) := by
          congr 1; rw [htake_len]
        rw [hidx, pWord_getElem_ge (by omega) (by omega), pWord_getElem_ge hge hi,
          ← periodTenLetter_mod_ten (s₀ + (a + 2 + r + (i - (a + 2)) - a)),
          ← periodTenLetter_mod_ten (s₀ + 3 + (i - a))]
        congr 1
        omega

private lemma cutQuot_pWord_sub_one {a s₀ N r : ℕ} (hr3 : r % 10 = 3) (hN : r + 1 ≤ N)
    (he3 : (s₀ + N) % 10 = 3) :
    cutQuot (pWord a s₀ N) r (a + (N - r - 1)) = pWord a s₀ (N - r) := by
  rw [cutQuot_def]
  apply List.ext_getElem
  · rw [List.length_append, List.length_take, List.length_drop, length_pWord, length_pWord]; omega
  · intro i hi1 _
    have hi : i < a + (N - r) := by
      rw [List.length_append, List.length_take, List.length_drop, length_pWord] at hi1; omega
    have htake_len : ((pWord a s₀ N).take (a + (N - r - 1))).length = a + (N - r - 1) := by
      rw [List.length_take, length_pWord]; omega
    by_cases hia : i < a
    · rw [List.getElem_append_left (by rw [htake_len]; omega), List.getElem_take,
        pWord_getElem_lt hia, pWord_getElem_lt hia]
    · have hge : a ≤ i := Nat.le_of_not_lt hia
      by_cases hi1' : i < a + (N - r - 1)
      · rw [List.getElem_append_left (by rw [htake_len]; exact hi1'), List.getElem_take,
          pWord_getElem_ge hge (by omega), pWord_getElem_ge hge hi]
      · have hge1 : a + (N - r - 1) ≤ i := Nat.le_of_not_lt hi1'
        have hi_eq : i = a + (N - r - 1) := by omega
        subst hi_eq
        rw [List.getElem_append_right (by rw [htake_len]), List.getElem_drop]
        have hidx : (pWord a s₀ N)[a + (N - r - 1) + r +
            (a + (N - r - 1) - ((pWord a s₀ N).take (a + (N - r - 1))).length)]'(by
            rw [length_pWord]; omega) =
            (pWord a s₀ N)[a + (N - r - 1) + r]'(by rw [length_pWord]; omega) := by
          congr 1; rw [htake_len]; omega
        rw [hidx, pWord_getElem_ge (by omega) (by omega), pWord_getElem_ge hge hi,
          ← periodTenLetter_mod_ten (s₀ + (a + (N - r - 1) + r - a)),
          ← periodTenLetter_mod_ten (s₀ + (a + (N - r - 1) - a)),
          show (s₀ + (a + (N - r - 1) + r - a)) % 10 = 2 by omega,
          show (s₀ + (a + (N - r - 1) - a)) % 10 = 9 by omega]
        decide

/-- Coaction stability of `pWord a s₀ N` at odd cut length $r \equiv 3 \pmod{10}$: the interior
Goncharov cut sum lies in the unramified tensor subspace under the weight-induction hypothesis. -/
theorem pWord_deriv_mod_three {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hrN : r ≤ N) (hr3 : r % 10 = 3)
    (ih : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos)) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  set w := pWord a s₀ N
  have hlen : w.length = a + N := length_pWord a s₀ N
  let S₁ : Finset ℕ := if (s₀ = 0 ∨ s₀ = 5) ∧ r + 2 ≤ N then {2} else ∅
  let S₂ : Finset ℕ := if (s₀ + N) % 10 = 3 ∧ r + 1 ≤ N then {N - r - 1} else ∅
  let S₃ : Finset ℕ := if (s₀ + N) % 10 = 3 then {N - r} else ∅
  let S : Finset ℕ := S₁ ∪ S₂ ∪ S₃
  let τ : ℕ → ℕ := fun m ↦
    let t := (s₀ + m) % 10
    if t = 0 ∨ t = 5 then m + 1
    else if t = 1 ∨ t = 6 then m - 1
    else if t = 4 ∨ t = 9 then m + 3
    else m - 3
  have hS : ∀ m ∈ S, m < N + 1 - r := by
    intro m hm
    rcases Finset.mem_union.mp hm with hm12 | hm3
    · rcases Finset.mem_union.mp hm12 with hm1 | hm2
      · dsimp only [S₁] at hm1
        split_ifs at hm1 with hc
        · rw [Finset.mem_singleton] at hm1; subst hm1; omega
        · simp at hm1
      · dsimp only [S₂] at hm2
        split_ifs at hm2 with hc
        · rw [Finset.mem_singleton] at hm2; subst hm2; omega
        · simp at hm2
    · dsimp only [S₃] at hm3
      split_ifs at hm3 with hc
      · rw [Finset.mem_singleton] at hm3; subst hm3; omega
      · simp at hm3
  have hnS_of_mod : ∀ {m' : ℕ}, m' + r ≤ N → (s₀ + m') % 10 ≠ 2 → (s₀ + m') % 10 ≠ 7 →
      (s₀ + m') % 10 ≠ 9 → (s₀ + m') % 10 ≠ 0 → m' ∉ S := by
    intro m' _ h2 h7 h9 h0 hm'
    rcases Finset.mem_union.mp hm' with hm12 | hm3
    · rcases Finset.mem_union.mp hm12 with hm1 | hm2
      · dsimp only [S₁] at hm1
        split_ifs at hm1 with hc
        · rw [Finset.mem_singleton] at hm1; subst hm1
          rcases hc.1 with rfl | rfl <;> omega
        · simp at hm1
      · dsimp only [S₂] at hm2
        split_ifs at hm2 with hc
        · rw [Finset.mem_singleton] at hm2; subst hm2; omega
        · simp at hm2
    · dsimp only [S₃] at hm3
      split_ifs at hm3 with hc
      · rw [Finset.mem_singleton] at hm3; subst hm3; omega
      · simp at hm3
  have hsurv : ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero w .pos (a + m) =
      ∑ m ∈ S, cutTerm r .zero w .pos (a + m) := by
    refine sum_range_eq_sum_survivors (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m))
      S hS τ ?_
    intro m hm hmS
    have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
    rcases mod_ten_split (s₀ + m) with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
    · have hne : m ≠ N - r := by
        intro hEq
        apply hmS
        exact Finset.mem_union_right _
          (by simp [S₃, show (s₀ + N) % 10 = 3 by omega, hEq])
      have hm_lt : m + 1 + r ≤ N := by omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 10 = 1 by omega]
      have hnS : m + 1 ∉ S := hnS_of_mod hm_lt (by omega) (by omega) (by omega) (by omega)
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 3 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 0 by omega, show (s₀ + m + r) % 10 = 3 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 4 by omega, show (s₀ + m + 9) % 10 = 9 by omega]
        decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 0 by omega]; omega
      have hnS : m - 1 ∉ S := by
        intro hm'
        rcases Finset.mem_union.mp hm' with hm12 | hm3
        · rcases Finset.mem_union.mp hm12 with hm1' | hm2'
          · dsimp only [S₁] at hm1'
            split_ifs at hm1' with hc
            · rw [Finset.mem_singleton] at hm1'
              rcases hc.1 with rfl | rfl <;> omega
            · simp at hm1'
          · dsimp only [S₂] at hm2'
            split_ifs at hm2' with hc
            · rw [Finset.mem_singleton] at hm2'; omega
            · simp at hm2'
        · dsimp only [S₃] at hm3
          split_ifs at hm3 with hc
          · rw [Finset.mem_singleton] at hm3; omega
          · simp at hm3
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 0 by omega, show (s₀ + (m - 1) + r) % 10 = 3 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 0 by omega, show (s₀ + (m - 1) + r) % 10 = 3 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 4 by omega, show (s₀ + (m - 1) + 9) % 10 = 9 by omega]
        decide
    · have hm3 : 3 ≤ m := by
        by_contra hlt
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · have hs0 : s₀ = 0 := by rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
          apply hmS
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by simp [S₁, hs0, show r + 2 ≤ N by omega]))
      have hτm : τ m = m - 3 := by simp [τ, ht]
      have hτm' : τ (m - 3) = m := by
        simp [τ, show (s₀ + (m - 3)) % 10 = 9 by omega]; omega
      have hnS : m - 3 ∉ S := by
        intro hm'
        rcases Finset.mem_union.mp hm' with hm12 | hm3'
        · rcases Finset.mem_union.mp hm12 with hm1' | hm2'
          · dsimp only [S₁] at hm1'
            split_ifs at hm1' with hc
            · rw [Finset.mem_singleton] at hm1'
              rcases hc.1 with rfl | rfl <;> omega
            · simp at hm1'
          · dsimp only [S₂] at hm2'
            split_ifs at hm2' with hc
            · rw [Finset.mem_singleton] at hm2'; omega
            · simp at hm2'
        · dsimp only [S₃] at hm3'
          split_ifs at hm3' with hc
          · rw [Finset.mem_singleton] at hm3'; omega
          · simp at hm3'
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm3 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 3)),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + r),
            show (s₀ + (m - 3)) % 10 = 9 by omega, show (s₀ + (m - 3) + r) % 10 = 2 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 3) + 1),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + 1 + r),
            show (s₀ + (m - 3) + 1) % 10 = 0 by omega,
            show (s₀ + (m - 3) + 1 + r) % 10 = 3 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 3) + 2),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + 2 + r),
            show (s₀ + (m - 3) + 2) % 10 = 1 by omega,
            show (s₀ + (m - 3) + 2 + r) % 10 = 4 by omega]
          decide
      · rw [show (s₀ + m + 9) % 10 = 1 by omega, show (s₀ + (m - 3) + r) % 10 = 2 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 5 by omega, show (s₀ + (m - 3) + 9) % 10 = 8 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 2 by omega, show (s₀ + m + r) % 10 = 6 by omega]
      decide
    · have hm_lt : m + 3 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        have h2 : m + 1 + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + 1 + r by omega] at this
          omega
        have h3 : m + 2 + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + 2 + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 3 := by simp [τ, ht]
      have hτm' : τ (m + 3) = m := by simp [τ, show (s₀ + (m + 3)) % 10 = 7 by omega]
      have hnS : m + 3 ∉ S := by
        intro hm'
        rcases Finset.mem_union.mp hm' with hm12 | hm3'
        · rcases Finset.mem_union.mp hm12 with hm1' | hm2'
          · dsimp only [S₁] at hm1'
            split_ifs at hm1' with hc
            · rw [Finset.mem_singleton] at hm1'; omega
            · simp at hm1'
          · dsimp only [S₂] at hm2'
            split_ifs at hm2' with hc
            · rw [Finset.mem_singleton] at hm2'; omega
            · simp at hm2'
        · dsimp only [S₃] at hm3'
          split_ifs at hm3' with hc
          · rw [Finset.mem_singleton] at hm3'; omega
          · simp at hm3'
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + m),
            ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 7 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 1),
            ← periodTenLetter_mod_ten (s₀ + m + 1 + r),
            show (s₀ + m + 1) % 10 = 5 by omega, show (s₀ + m + 1 + r) % 10 = 8 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 2),
            ← periodTenLetter_mod_ten (s₀ + m + 2 + r),
            show (s₀ + m + 2) % 10 = 6 by omega, show (s₀ + m + 2 + r) % 10 = 9 by omega]
          decide
      · rw [show (s₀ + m + 3 + 9) % 10 = 6 by omega, show (s₀ + m + r) % 10 = 7 by omega]
        decide
      · rw [show (s₀ + m + 3 + r) % 10 = 0 by omega, show (s₀ + m + 9) % 10 = 3 by omega]
        decide
    · have hm_lt : m + 1 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 1 := by simp [τ, ht]
      have hτm' : τ (m + 1) = m := by simp [τ, show (s₀ + (m + 1)) % 10 = 6 by omega]
      have hnS : m + 1 ∉ S := hnS_of_mod hm_lt (by omega) (by omega) (by omega) (by omega)
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
          ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 8 by omega]
        decide
      · rw [show (s₀ + m + 1 + 9) % 10 = 5 by omega, show (s₀ + m + r) % 10 = 8 by omega]
        decide
      · rw [show (s₀ + m + 1 + r) % 10 = 9 by omega, show (s₀ + m + 9) % 10 = 4 by omega]
        decide
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
      have hτm : τ m = m - 1 := by simp [τ, ht]
      have hτm' : τ (m - 1) = m := by
        simp [τ, show (s₀ + (m - 1)) % 10 = 5 by omega]; omega
      have hnS : m - 1 ∉ S := hnS_of_mod (by omega) (by omega) (by omega) (by omega) (by omega)
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm1 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
          ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
          show (s₀ + (m - 1)) % 10 = 5 by omega, show (s₀ + (m - 1) + r) % 10 = 8 by omega]
        decide
      · rw [show (s₀ + m + 9) % 10 = 5 by omega, show (s₀ + (m - 1) + r) % 10 = 8 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 9 by omega, show (s₀ + (m - 1) + 9) % 10 = 4 by omega]
        decide
    · have hm3 : 3 ≤ m := by
        by_contra hlt
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
        · rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
        · have hs5 : s₀ = 5 := by rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
          apply hmS
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (by simp [S₁, hs5, show r + 2 ≤ N by omega]))
      have hτm : τ m = m - 3 := by simp [τ, ht]
      have hτm' : τ (m - 3) = m := by
        simp [τ, show (s₀ + (m - 3)) % 10 = 4 by omega]; omega
      have hnS : m - 3 ∉ S := hnS_of_mod (by omega) (by omega) (by omega) (by omega) (by omega)
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_rev_back hs₀ he hodd hm3 hm_le (fun j hj ↦ ?_) ?_ ?_ (by omega)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 3)),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + r),
            show (s₀ + (m - 3)) % 10 = 4 by omega, show (s₀ + (m - 3) + r) % 10 = 7 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 3) + 1),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + 1 + r),
            show (s₀ + (m - 3) + 1) % 10 = 5 by omega,
            show (s₀ + (m - 3) + 1 + r) % 10 = 8 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + (m - 3) + 2),
            ← periodTenLetter_mod_ten (s₀ + (m - 3) + 2 + r),
            show (s₀ + (m - 3) + 2) % 10 = 6 by omega,
            show (s₀ + (m - 3) + 2 + r) % 10 = 9 by omega]
          decide
      · rw [show (s₀ + m + 9) % 10 = 6 by omega, show (s₀ + (m - 3) + r) % 10 = 7 by omega]
        decide
      · rw [show (s₀ + m + r) % 10 = 0 by omega, show (s₀ + (m - 3) + 9) % 10 = 3 by omega]
        decide
    · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
      rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + m + 9) % 10 = 7 by omega, show (s₀ + m + r) % 10 = 1 by omega]
      decide
    · have hne : m ≠ N - r - 1 := by
        intro hEq
        have hNeq : m + r ≠ N := by
          intro hE
          have := he
          rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        have he3 : (s₀ + N) % 10 = 3 := by
          have := he; rw [isValidEnd_iff] at this; omega
        have hr_ltN : r < N := by omega
        apply hmS
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (by simp [S₂, he3, hr_ltN, hEq]))
      have hm_lt : m + 3 + r ≤ N := by
        have h1 : m + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at this
          omega
        have h2 : m + 1 + r ≠ N := by omega
        have h3 : m + 2 + r ≠ N := by
          intro hEq; have := he; rw [isValidEnd_iff, show s₀ + N = s₀ + m + 2 + r by omega] at this
          omega
        omega
      have hτm : τ m = m + 3 := by simp [τ, ht]
      have hτm' : τ (m + 3) = m := by simp [τ, show (s₀ + (m + 3)) % 10 = 2 by omega]
      have hnS : m + 3 ∉ S := by
        intro hm'
        rcases Finset.mem_union.mp hm' with hm12 | hm3'
        · rcases Finset.mem_union.mp hm12 with hm1' | hm2'
          · dsimp only [S₁] at hm1'
            split_ifs at hm1' with hc
            · rw [Finset.mem_singleton] at hm1'; omega
            · simp at hm1'
          · dsimp only [S₂] at hm2'
            split_ifs at hm2' with hc
            · rw [Finset.mem_singleton] at hm2'; omega
            · simp at hm2'
        · dsimp only [S₃] at hm3'
          split_ifs at hm3' with hc
          · rw [Finset.mem_singleton] at hm3'; omega
          · simp at hm3'
      refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hnS,
        by rw [hτm]; exact hτm', ?_⟩
      rw [hτm]
      refine pWord_cutTerm_add_eq_zero_of_reverse hs₀ he hodd hm_lt (fun j hj ↦ ?_) ?_ ?_
        (by omega)
      · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
        · rw [add_zero, ← periodTenLetter_mod_ten (s₀ + m),
            ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 2 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 1),
            ← periodTenLetter_mod_ten (s₀ + m + 1 + r),
            show (s₀ + m + 1) % 10 = 0 by omega, show (s₀ + m + 1 + r) % 10 = 3 by omega]
          decide
        · rw [← periodTenLetter_mod_ten (s₀ + m + 2),
            ← periodTenLetter_mod_ten (s₀ + m + 2 + r),
            show (s₀ + m + 2) % 10 = 1 by omega, show (s₀ + m + 2 + r) % 10 = 4 by omega]
          decide
      · rw [show (s₀ + m + 3 + 9) % 10 = 1 by omega, show (s₀ + m + r) % 10 = 2 by omega]
        decide
      · rw [show (s₀ + m + 3 + r) % 10 = 5 by omega, show (s₀ + m + 9) % 10 = 8 by omega]
        decide
  rw [hsurv]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rcases Finset.mem_union.mp hm with hm12 | hm3
  · rcases Finset.mem_union.mp hm12 with hm1 | hm2
    · dsimp only [S₁] at hm1
      split_ifs at hm1 with hc
      · rw [Finset.mem_singleton] at hm1; subst hm1
        rcases hc with ⟨hs05, hr2⟩
        rw [cutTerm_def, cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
          cutSub_pWord_add (by omega), cutQuot_pWord_add_two hr3 hr2 hs05,
          show a + N - r = a + (N - r) by omega]
        rcases hs05 with rfl | rfl
        · have hl1 : periodTenLetter (0 + 2 + 9) = .zero := rfl
          have hr1 : periodTenLetter (0 + 2 + r) = .neg := by
            rw [← periodTenLetter_mod_ten, show (0 + 2 + r) % 10 = 5 by omega]; decide
          rw [hl1, hr1, motivicIterInt_zero_neg,
            pWord_cons_zero_of_mod hodd.pos (by decide : periodTenLetter (0 + 2) = .zero),
            pWord_negateWord, show (0 + 2 + 1) % 10 + 5 = 8 by rfl]
          have ihL := ih 1 8 (r - 1) (by simp [isValidStart_iff])
            (by simp [isValidEnd_iff]; omega) (by omega)
          have ihR := ih a 3 (N - r) (by simp [isValidStart_iff])
            (by simp [isValidEnd_iff] at he ⊢; omega) (by omega)
          rw [show 1 + (r - 1) = r by omega] at ihL
          exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
        · have hl1 : periodTenLetter (5 + 2 + 9) = .zero := rfl
          have hr1 : periodTenLetter (5 + 2 + r) = .pos := by
            rw [← periodTenLetter_mod_ten, show (5 + 2 + r) % 10 = 0 by omega]; decide
          rw [hl1, hr1,
            pWord_cons_zero_of_mod hodd.pos (by decide : periodTenLetter (5 + 2) = .zero),
            show (5 + 2 + 1) % 10 = 8 by rfl]
          have ihL := ih 1 8 (r - 1) (by simp [isValidStart_iff])
            (by simp [isValidEnd_iff]; omega) (by omega)
          have ihR := ih a 8 (N - r) (by simp [isValidStart_iff])
            (by simp [isValidEnd_iff] at he ⊢; omega) (by omega)
          rw [show 1 + (r - 1) = r by omega] at ihL
          exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
      · simp at hm1
    · dsimp only [S₂] at hm2
      split_ifs at hm2 with hc
      · rw [Finset.mem_singleton] at hm2; subst hm2
        rcases hc with ⟨he3, hr1⟩
        rw [cutTerm_def, cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
          cutSub_pWord_add (by omega), cutQuot_pWord_sub_one hr3 hr1 he3,
          ← periodTenLetter_mod_ten (s₀ + (N - r - 1) + 9),
          ← periodTenLetter_mod_ten (s₀ + (N - r - 1) + r),
          show (s₀ + (N - r - 1) + 9) % 10 = 8 by omega,
          show (s₀ + (N - r - 1) + r) % 10 = 2 by omega]
        have hneg : periodTenLetter 8 = .neg := rfl
        have hzero : periodTenLetter 2 = .zero := rfl
        rw [hneg, hzero, motivicIterInt_neg_zero,
          show (pWord 0 (s₀ + (N - r - 1)) r).length = r by rw [length_pWord, zero_add],
          ← pWord_mod_ten 0 (s₀ + (N - r - 1)) r,
          show (s₀ + (N - r - 1)) % 10 = 9 by omega,
          ← pWord_cutSub_negate_reverse (s₀ := 0) (m := 9) (m' := 7) (by omega),
          show (0 + 7 : ℕ) = 7 by rfl,
          pWord_cons_zero_of_mod hodd.pos (by decide : periodTenLetter 7 = .zero),
          show (7 + 1) % 10 = 8 by rfl]
        have ihL := ih 1 8 (r - 1) (by simp [isValidStart_iff])
          (by simp [isValidEnd_iff]; omega) (by omega)
        have ihR := ih a s₀ (N - r) hs₀ (by simp [isValidEnd_iff]; omega) (by omega)
        rw [show 1 + (r - 1) = r by omega] at ihL
        rw [show a + N - r = a + (N - r) by omega]
        exact tmul_mem_unramifiedTensor_of_isUnramified (isUnramified_smul _ ihL) ihR
      · simp at hm2
  · dsimp only [S₃] at hm3
    split_ifs at hm3 with hc
    · rw [Finset.mem_singleton] at hm3; subst hm3
      rw [cutTerm_def, cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
        cutSub_pWord_add (by omega), cutQuot_pWord_end hrN,
        ← periodTenLetter_mod_ten (s₀ + (N - r) + 9),
        ← periodTenLetter_mod_ten (s₀ + (N - r) + r),
        show (s₀ + (N - r) + 9) % 10 = 9 by omega, show (s₀ + (N - r) + r) % 10 = 3 by omega,
        ← pWord_mod_ten 0 (s₀ + (N - r)) r, show (s₀ + (N - r)) % 10 = 0 by omega]
      have hzero : periodTenLetter 9 = .zero := rfl
      have hpos : periodTenLetter 3 = .pos := rfl
      rw [hzero, hpos]
      have ihL := ih 0 0 r (by simp [isValidStart_iff])
        (by simp [isValidEnd_iff]; omega) (by omega)
      have ihR := ih a s₀ (N - r) hs₀ (by simp [isValidEnd_iff]; omega) (by omega)
      rw [zero_add] at ihL
      rw [show a + N - r = a + (N - r) by omega]
      exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR
    · simp at hm3

/-- Unified unramifiedness of every valid period-10 integral
$I^{\mathfrak{m}}(0; \mathtt{pWord}\;a\;s_0\;N; 1)$ by strong induction on weight $w = a + N$. -/
theorem pWord_isUnramified :
    ∀ (w a s₀ N : ℕ), a + N = w → IsValidStart s₀ → IsValidEnd (s₀ + N) →
      IsUnramified w (motivicIterInt .zero (pWord a s₀ N) .pos) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro a s₀ N haw hs₀ he
    subst haw
    rcases eq_or_ne N 0 with rfl | hN_ne
    · rw [pWord_zero_right, add_zero]
      rcases eq_or_ne a 0 with rfl | ha_ne
      · rw [List.replicate_zero, motivicIterInt_nil, ← motivicZeta_zero]
        exact isUnramified_motivicZeta 0
      · rw [motivicIterInt_replicate_eq_zero (Nat.pos_of_ne_zero ha_ne)
          LevelTwoLetter.isLevelOne_zero]
        exact isUnramified_zero a
    · have hwt : motivicIterInt .zero (pWord a s₀ N) .pos ∈ motivicWeightPiece (a + N) := by
        simpa only [length_pWord] using motivicIterInt_mem_weightPiece .zero (pWord a s₀ N) .pos
      rw [isUnramified_iff_deriv hwt]
      refine ⟨deriv_one_pWord hs₀ he, fun r hodd hr ↦ ?_⟩
      have ih' : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
          IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos) :=
        fun a' s₀' N' hs' he' hlt ↦ ih (a' + N') hlt a' s₀' N' rfl hs' he'
      refine pWord_deriv_sum_split hs₀ he hodd hr ih' fun hrN ↦ ?_
      have hmod10 : r % 10 = 1 ∨ r % 10 = 3 ∨ r % 10 = 5 ∨ r % 10 = 7 ∨ r % 10 = 9 := by
        have := Nat.odd_iff.mp hodd; omega
      rcases hmod10 with hr1 | hr3 | hr5 | hr7 | hr9
      · rw [pWord_deriv_mod_one hs₀ he hodd hrN hr1]; exact Submodule.zero_mem _
      · exact pWord_deriv_mod_three hs₀ he hodd hr hrN hr3 ih'
      · exact pWord_deriv_mod_five hs₀ he hodd hr hrN hr5 ih'
      · exact pWord_deriv_mod_seven hs₀ he hodd hr hrN hr7 ih'
      · rw [pWord_deriv_mod_nine hs₀ he hodd hrN hr9]; exact Submodule.zero_mem _

end PeriodTenDerivations

section SectionFourAndFiveTheorems

private lemma isUnramified_pWord_of_eulerWord {a s₀ N : ℕ} {s : List SignedIndex}
    (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N))
    (hword : eulerWord a s = pWord a s₀ N) (hwt : SignedIndex.weight s = N) :
    IsUnramified (a + SignedIndex.weight s) (motivicEulerSum a s) := by
  rw [hwt, motivicEulerSum_eq_iterInt, hword]
  exact pWord_isUnramified (a + N) a s₀ N rfl hs₀ he

private lemma isValidEnd_of_parity (s₀ s₁ c l : ℕ)
    (h0 : (s₀ + c) % 10 = 0 ∨ (s₀ + c) % 10 = 3)
    (h1 : (s₁ + 5 + c) % 10 = 0 ∨ (s₁ + 5 + c) % 10 = 3) :
    IsValidEnd ((if Even l then s₀ else s₁) + (5 * l + c)) := by
  rw [isValidEnd_iff]
  by_cases hl : Even l
  · obtain ⟨m, rfl⟩ := hl
    simp only [Even.add_self, ↓reduceIte]
    rw [show s₀ + (5 * (m + m) + c) = s₀ + c + 10 * m by ring, Nat.add_mul_mod_self_left]
    exact h0
  · obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
    simp only [hl, ↓reduceIte]
    rw [hm, show s₁ + (5 * (2 * m + 1) + c) = s₁ + 5 + c + 10 * m by ring,
      Nat.add_mul_mod_self_left]
    exact h1

private lemma isUnramified_idx23_all (a l : ℕ) :
    IsUnramified (a + 5 * l) (motivicEulerSum a (idx23 l)) := by
  have hs : IsValidStart (if Even l then 3 else 8) := by
    by_cases hl : Even l <;> simp [hl, isValidStart_iff]
  have he : IsValidEnd ((if Even l then 3 else 8) + (5 * l + 0)) :=
    isValidEnd_of_parity 3 8 0 l (by decide) (by decide)
  rw [add_zero] at he
  have h := isUnramified_pWord_of_eulerWord hs he (eulerWord_idx23 a l) (weight_idx23 l)
  rwa [weight_idx23] at h

private lemma isUnramified_idx232_all (a l : ℕ) :
    IsUnramified (a + (5 * l + 2)) (motivicEulerSum a (idx232 l)) := by
  have hs : IsValidStart (if Even l then 8 else 3) := by
    by_cases hl : Even l <;> simp [hl, isValidStart_iff]
  have he : IsValidEnd ((if Even l then 8 else 3) + (5 * l + 2)) :=
    isValidEnd_of_parity 8 3 2 l (by decide) (by decide)
  have h := isUnramified_pWord_of_eulerWord hs he (eulerWord_idx232 a l) (weight_idx232 l)
  rwa [weight_idx232] at h

private lemma isUnramified_idx32_all (a l : ℕ) :
    IsUnramified (a + 5 * l) (motivicEulerSum a (idx32 l)) := by
  have hs : IsValidStart (if Even l then 0 else 5) := by
    by_cases hl : Even l <;> simp [hl, isValidStart_iff]
  have he : IsValidEnd ((if Even l then 0 else 5) + (5 * l + 0)) :=
    isValidEnd_of_parity 0 5 0 l (by decide) (by decide)
  rw [add_zero] at he
  have h := isUnramified_pWord_of_eulerWord hs he (eulerWord_idx32 a l) (weight_idx32 l)
  rwa [weight_idx32] at h

private lemma isUnramified_idx323_all (a l : ℕ) :
    IsUnramified (a + (5 * l + 3)) (motivicEulerSum a (idx323 l)) := by
  have hs : IsValidStart (if Even l then 0 else 5) := by
    by_cases hl : Even l <;> simp [hl, isValidStart_iff]
  have he : IsValidEnd ((if Even l then 0 else 5) + (5 * l + 3)) :=
    isValidEnd_of_parity 0 5 3 l (by decide) (by decide)
  have h := isUnramified_pWord_of_eulerWord hs he (eulerWord_idx323 a l) (weight_idx323 l)
  rwa [weight_idx323] at h

/-- For every $\ell \in \mathbb{N}$, the eight motivic Euler sum families at $a = 0$ and $a = 1$,
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell)$,
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell, \overline{2})$,
$\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell)$, and
$\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell, 3)$ ($a \in \{0, 1\}$), are all unramified. -/
theorem lem_2bar3Motivic (l : ℕ) :
    IsUnramified (5 * l) (motivicEulerSum 0 (idx23 l)) ∧
      IsUnramified (5 * l + 2) (motivicEulerSum 0 (idx232 l)) ∧
      IsUnramified (1 + 5 * l) (motivicEulerSum 1 (idx23 l)) ∧
      IsUnramified (1 + (5 * l + 2)) (motivicEulerSum 1 (idx232 l)) ∧
      IsUnramified (5 * l) (motivicEulerSum 0 (idx32 l)) ∧
      IsUnramified (5 * l + 3) (motivicEulerSum 0 (idx323 l)) ∧
      IsUnramified (1 + 5 * l) (motivicEulerSum 1 (idx32 l)) ∧
      IsUnramified (1 + (5 * l + 3)) (motivicEulerSum 1 (idx323 l)) :=
  ⟨by simpa only [zero_add] using isUnramified_idx23_all 0 l,
    by simpa only [zero_add] using isUnramified_idx232_all 0 l,
    isUnramified_idx23_all 1 l,
    isUnramified_idx232_all 1 l,
    by simpa only [zero_add] using isUnramified_idx32_all 0 l,
    by simpa only [zero_add] using isUnramified_idx323_all 0 l,
    isUnramified_idx32_all 1 l,
    isUnramified_idx323_all 1 l⟩

/-- For all integers $a, \ell \ge 0$, the four motivic Euler sum families
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell)$,
$\zeta_a^{\mathfrak{m}}(\{\overline{2}, 3\}_\ell, \overline{2})$,
$\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell)$, and
$\zeta_a^{\mathfrak{m}}(\{3, \overline{2}\}_\ell, 3)$ are all unramified. -/
theorem thm_2bar3Motivic (a l : ℕ) :
    IsUnramified (a + 5 * l) (motivicEulerSum a (idx23 l)) ∧
      IsUnramified (a + 5 * l + 2) (motivicEulerSum a (idx232 l)) ∧
      IsUnramified (a + 5 * l) (motivicEulerSum a (idx32 l)) ∧
      IsUnramified (a + 5 * l + 3) (motivicEulerSum a (idx323 l)) :=
  ⟨isUnramified_idx23_all a l,
    by simpa only [add_assoc] using isUnramified_idx232_all a l,
    isUnramified_idx32_all a l,
    by simpa only [add_assoc] using isUnramified_idx323_all a l⟩

/-- For every integer $a \ge 0$, the five depth-$\le 3$ motivic Euler sums
$\zeta_a^{\mathfrak{m}}(\overline{2})$, $\zeta_a^{\mathfrak{m}}(\overline{2}, 3)$,
$\zeta_a^{\mathfrak{m}}(\overline{2}, 3, \overline{2})$,
$\zeta_a^{\mathfrak{m}}(3, \overline{2})$, and
$\zeta_a^{\mathfrak{m}}(3, \overline{2}, 3)$ are all unramified. -/
theorem lem_2bar3_depth_le_three (a : ℕ) :
    IsUnramified (a + 2) (motivicEulerSum a [.neg 2]) ∧
      IsUnramified (a + 5) (motivicEulerSum a [.neg 2, .pos 3]) ∧
      IsUnramified (a + 7) (motivicEulerSum a [.neg 2, .pos 3, .neg 2]) ∧
      IsUnramified (a + 5) (motivicEulerSum a [.pos 3, .neg 2]) ∧
      IsUnramified (a + 8) (motivicEulerSum a [.pos 3, .neg 2, .pos 3]) := by
  have h0 := thm_2bar3Motivic a 0
  have h1 := thm_2bar3Motivic a 1
  have e0 : idx232 0 = [.neg 2] := rfl
  have e1 : idx23 1 = [.neg 2, .pos 3] := rfl
  have e2 : idx232 1 = [.neg 2, .pos 3, .neg 2] := rfl
  have e3 : idx32 1 = [.pos 3, .neg 2] := rfl
  have e4 : idx323 1 = [.pos 3, .neg 2, .pos 3] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [e0] using h0.2.1
  · simpa [e1] using h1.1
  · simpa [e2] using h1.2.1
  · simpa [e3] using h1.2.2.1
  · simpa [e4] using h1.2.2.2

end SectionFourAndFiveTheorems

end Papers.arxiv_2309_06925
