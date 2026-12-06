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

public import Papers.arxiv_2309_06925.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Subsections 3.3--3.8 & Section 4: Period-10 Words for $\{\overline{2}, 3\}_\ell$

This module develops the unified period-10 word encoding `pWord a s₀ N` covering all eight motivic
Euler sum families of Lemma 3.1 (`lem:2bar3Motivic`) and Theorem 1.1 (`thm:2bar3Motivic`) in Ce Xu
and Jianqiang Zhao, *On some unramified families of motivic Euler sums* (`arXiv:2309.06925v1`),
and establishes $D_1$-vanishing along with the leading-zero and residue $r \equiv 1, 9 \pmod{10}$
derivation lemmas used in `TwoBarThree.lean`.

## Main declarations

- `Papers.arxiv_2309_06925.periodTenLetter`, `Papers.arxiv_2309_06925.pWord`,
  `Papers.arxiv_2309_06925.IsValidStart`, `Papers.arxiv_2309_06925.IsValidEnd`: period-10
  word encoding of $\{\overline{2}, 3\}$ and $\{3, \overline{2}\}$ families.
- `Papers.arxiv_2309_06925.idx23`, `Papers.arxiv_2309_06925.idx232`,
  `Papers.arxiv_2309_06925.idx32`, `Papers.arxiv_2309_06925.idx323`: index compositions and
  their `eulerWord` identifications with `pWord`.
- `Papers.arxiv_2309_06925.deriv_one_pWord`, `Papers.arxiv_2309_06925.pWord_deriv_mod_one`,
  `Papers.arxiv_2309_06925.pWord_deriv_mod_nine`: $D_1$-vanishing and cut cancellation for
  $r \equiv 1, 9 \pmod{10}$.

## Source correspondence

Corresponds to Subsections 3.3--3.8 and Section 4 of `main.tex`
(`arXiv:2309.06925v1`):
- Equations `(1.2)`--`(1.3)` (`\label{equ:2bar3original}`, `\label{equ:13bar2original}`) and
  Lemma 3.1 (`\label{lem:2bar3Motivic}`): `idx23`, `idx232`, `idx32`, `idx323`, `pWord`
- Subsubsection 3.4.4 (`\label{subsec:2bar3caser=11}`): `pWord_deriv_mod_one`,
  `pWord_deriv_mod_nine`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section PeriodTenWords

/-- The period-10 letter sequence encoding all $\{\overline{2}, 3\}$ and $\{3, \overline{2}\}$
families: $+1$ at residues $0, 3 \pmod{10}$, $-1$ at residues $5, 8 \pmod{10}$, and $0$
elsewhere. -/
def periodTenLetter (k : ℕ) : LevelTwoLetter :=
  match k % 10 with
  | 0 | 3 => .pos
  | 5 | 8 => .neg
  | _ => .zero

/-- Valid starting residues $s_0 \in \{0, 3, 5, 8\}$ for period-10 slices. -/
def IsValidStart (s₀ : ℕ) : Prop :=
  s₀ = 0 ∨ s₀ = 3 ∨ s₀ = 5 ∨ s₀ = 8

/-- Valid right-endpoint residues $e \equiv 0, 3 \pmod{10}$ (where `periodTenLetter e = .pos`). -/
def IsValidEnd (e : ℕ) : Prop :=
  e % 10 = 0 ∨ e % 10 = 3

/-- Unified level-two word $0^a \cdot P[s_0, \dots, s_0 + N - 1]$ for all $\{\overline{2}, 3\}$
and $\{3, \overline{2}\}$ compositions. -/
def pWord (a s₀ N : ℕ) : List LevelTwoLetter :=
  List.replicate a .zero ++ List.ofFn (fun i : Fin N ↦ periodTenLetter (s₀ + i))

theorem periodTenLetter_def (k : ℕ) :
    periodTenLetter k = match k % 10 with | 0 | 3 => .pos | 5 | 8 => .neg | _ => .zero := rfl

theorem pWord_def (a s₀ N : ℕ) :
    pWord a s₀ N = List.replicate a .zero ++ List.ofFn (fun i : Fin N ↦ periodTenLetter (s₀ + i)) :=
  rfl

theorem isValidStart_iff (s₀ : ℕ) :
    IsValidStart s₀ ↔ s₀ = 0 ∨ s₀ = 3 ∨ s₀ = 5 ∨ s₀ = 8 := Iff.rfl

theorem isValidEnd_iff (e : ℕ) :
    IsValidEnd e ↔ e % 10 = 0 ∨ e % 10 = 3 := Iff.rfl

theorem periodTenLetter_mod_ten (k : ℕ) :
    periodTenLetter (k % 10) = periodTenLetter k := by
  simp only [periodTenLetter_def, Nat.mod_mod]

theorem periodTenLetter_add_ten (k : ℕ) :
    periodTenLetter (k + 10) = periodTenLetter k := by
  simp only [periodTenLetter_def, Nat.add_mod_right]

theorem periodTenLetter_add_five (k : ℕ) :
    periodTenLetter (k + 5) = (periodTenLetter k).negate := by
  rcases (by omega : k % 10 = 0 ∨ k % 10 = 1 ∨ k % 10 = 2 ∨ k % 10 = 3 ∨ k % 10 = 4 ∨
      k % 10 = 5 ∨ k % 10 = 6 ∨ k % 10 = 7 ∨ k % 10 = 8 ∨ k % 10 = 9) with
    h | h | h | h | h | h | h | h | h | h <;>
    simp [periodTenLetter_def, show (k + 5) % 10 = (k % 10 + 5) % 10 by omega, h]

theorem periodTenLetter_eq_of_sum_mod_ten {a b : ℕ} (h : (a + b) % 10 = 3) :
    periodTenLetter a = periodTenLetter b := by
  have ha : a % 10 < 10 := Nat.mod_lt a (by decide)
  have hb : b % 10 < 10 := Nat.mod_lt b (by decide)
  have hab : (a % 10 + b % 10) % 10 = 3 := by omega
  rcases (by omega : a % 10 = 0 ∨ a % 10 = 1 ∨ a % 10 = 2 ∨ a % 10 = 3 ∨ a % 10 = 4 ∨
      a % 10 = 5 ∨ a % 10 = 6 ∨ a % 10 = 7 ∨ a % 10 = 8 ∨ a % 10 = 9) with
    ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 | ha0 <;>
    simp [periodTenLetter_def, ha0, show b % 10 = (13 - a % 10) % 10 by omega]

theorem periodTenLetter_negate_of_sum_mod_ten {a b : ℕ} (h : (a + b) % 10 = 8) :
    (periodTenLetter a).negate = periodTenLetter b := by
  rw [← periodTenLetter_add_five]
  exact periodTenLetter_eq_of_sum_mod_ten (by omega)

theorem periodTenLetter_ne_zero_iff (k : ℕ) :
    periodTenLetter k ≠ .zero ↔ k % 10 = 0 ∨ k % 10 = 3 ∨ k % 10 = 5 ∨ k % 10 = 8 := by
  rcases (by omega : k % 10 = 0 ∨ k % 10 = 1 ∨ k % 10 = 2 ∨ k % 10 = 3 ∨ k % 10 = 4 ∨
      k % 10 = 5 ∨ k % 10 = 6 ∨ k % 10 = 7 ∨ k % 10 = 8 ∨ k % 10 = 9) with
    h | h | h | h | h | h | h | h | h | h <;>
    simp [periodTenLetter_def, h]

theorem periodTenLetter_of_isValidStart {s₀ : ℕ} (hs : IsValidStart s₀) :
    periodTenLetter (s₀ + 9) = .zero := by
  rcases hs with rfl | rfl | rfl | rfl <;> decide

theorem periodTenLetter_of_isValidEnd {e : ℕ} (he : IsValidEnd e) :
    periodTenLetter e = .pos := by
  rcases he with h | h <;> simp [periodTenLetter_def, h]

theorem isValidStart_mod_ten {k : ℕ} (h : periodTenLetter k ≠ .zero) :
    IsValidStart (k % 10) := by
  rw [periodTenLetter_ne_zero_iff] at h
  exact h

theorem isValidStart_add_five_mod_ten {s₀ : ℕ} (hs : IsValidStart s₀) :
    IsValidStart ((s₀ + 5) % 10) := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [isValidStart_iff]

theorem isValidEnd_add_five {e : ℕ} (he : e % 10 = 5 ∨ e % 10 = 8) :
    IsValidEnd (e + 5) := by
  rcases he with h | h <;> simp [isValidEnd_iff, show (e + 5) % 10 = (e % 10 + 5) % 10 by omega, h]

theorem length_pWord (a s₀ N : ℕ) : (pWord a s₀ N).length = a + N := by
  simp [pWord_def]

theorem pWord_getElem_lt {a s₀ N i : ℕ} (hi : i < a) :
    (pWord a s₀ N)[i]'(by rw [length_pWord]; omega) = .zero := by
  simp only [pWord_def]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]

theorem pWord_getElem_ge {a s₀ N i : ℕ} (hia : a ≤ i) (hiN : i < a + N) :
    (pWord a s₀ N)[i]'(by rw [length_pWord]; exact hiN) = periodTenLetter (s₀ + (i - a)) := by
  simp only [pWord_def]
  rw [List.getElem_append_right (by simp [hia])]
  simp

theorem pWord_zero_right (a s₀ : ℕ) : pWord a s₀ 0 = List.replicate a .zero := by
  simp [pWord_def]

theorem pWord_mod_ten (a s₀ N : ℕ) : pWord a (s₀ % 10) N = pWord a s₀ N := by
  apply List.ext_getElem (by rw [length_pWord, length_pWord])
  intro i hi1 _
  have hi : i < a + N := by rwa [length_pWord] at hi1
  by_cases hia : i < a
  · rw [pWord_getElem_lt hia, pWord_getElem_lt hia]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rw [pWord_getElem_ge hge hi, pWord_getElem_ge hge hi, ← periodTenLetter_mod_ten,
      ← periodTenLetter_mod_ten (s₀ + (i - a)), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem pWord_negateWord (a s₀ N : ℕ) :
    LevelTwoLetter.negateWord (pWord a s₀ N) = pWord a (s₀ + 5) N := by
  apply List.ext_getElem (by rw [LevelTwoLetter.length_negateWord, length_pWord, length_pWord])
  intro i hi1 _
  have hi : i < a + N := by rwa [LevelTwoLetter.length_negateWord, length_pWord] at hi1
  simp only [LevelTwoLetter.negateWord_def, List.getElem_map]
  by_cases hia : i < a
  · rw [pWord_getElem_lt hia, pWord_getElem_lt hia, LevelTwoLetter.negate_zero]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rw [pWord_getElem_ge hge hi, pWord_getElem_ge hge hi,
      show s₀ + 5 + (i - a) = (s₀ + (i - a)) + 5 by omega, periodTenLetter_add_five]

theorem pWord_add_right (a s₀ N₁ N₂ : ℕ) :
    pWord a s₀ (N₁ + N₂) = pWord a s₀ N₁ ++ pWord 0 (s₀ + N₁) N₂ := by
  apply List.ext_getElem (by simp [length_pWord]; omega)
  intro i hi1 _
  have hi : i < a + (N₁ + N₂) := by rwa [length_pWord] at hi1
  by_cases hia : i < a
  · rw [pWord_getElem_lt hia, List.getElem_append_left (by rw [length_pWord]; omega),
      pWord_getElem_lt hia]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    by_cases hi1' : i < a + N₁
    · rw [pWord_getElem_ge hge hi, List.getElem_append_left (by rw [length_pWord]; exact hi1'),
        pWord_getElem_ge hge hi1']
    · have hge1 : a + N₁ ≤ i := Nat.le_of_not_lt hi1'
      have hlen1 : (pWord a s₀ N₁).length = a + N₁ := length_pWord a s₀ N₁
      rw [pWord_getElem_ge hge hi, List.getElem_append_right (by rw [hlen1]; exact hge1)]
      have hidx : (pWord 0 (s₀ + N₁) N₂)[i - (pWord a s₀ N₁).length]'(by
          rw [hlen1, length_pWord]; omega) =
          (pWord 0 (s₀ + N₁) N₂)[i - (a + N₁)]'(by rw [length_pWord]; omega) := by
        congr 1; rw [hlen1]
      rw [hidx, pWord_getElem_ge (by omega) (by omega)]
      congr 1
      omega

theorem pWord_cons_zero_of_mod {a s₀ N : ℕ} (hN : 1 ≤ N) (hz : periodTenLetter s₀ = .zero) :
    pWord a s₀ N = pWord (a + 1) ((s₀ + 1) % 10) (N - 1) := by
  rw [pWord_mod_ten]
  apply List.ext_getElem (by rw [length_pWord, length_pWord]; omega)
  intro i hi1 _
  have hi : i < a + N := by rwa [length_pWord] at hi1
  by_cases hia : i < a
  · rw [pWord_getElem_lt hia, pWord_getElem_lt (by omega)]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [pWord_getElem_ge le_rfl hi, pWord_getElem_lt (by omega), Nat.sub_self, add_zero, hz]
    · rw [pWord_getElem_ge hge hi, pWord_getElem_ge (by omega) (by omega)]
      congr 1
      omega

end PeriodTenWords

section FamilyEncodings

/-- The repeated $\{\overline{2}, 3\}_\ell$ signed-index composition. -/
def idx23 (l : ℕ) : List SignedIndex :=
  List.flatten (List.replicate l [.neg 2, .pos 3])

/-- The composition $(\{\overline{2}, 3\}_\ell, \overline{2})$. -/
def idx232 (l : ℕ) : List SignedIndex :=
  idx23 l ++ [.neg 2]

/-- The repeated $\{3, \overline{2}\}_\ell$ signed-index composition. -/
def idx32 (l : ℕ) : List SignedIndex :=
  List.flatten (List.replicate l [.pos 3, .neg 2])

/-- The composition $(\{3, \overline{2}\}_\ell, 3)$. -/
def idx323 (l : ℕ) : List SignedIndex :=
  idx32 l ++ [.pos 3]

theorem idx23_def (l : ℕ) :
    idx23 l = List.flatten (List.replicate l [.neg 2, .pos 3]) := rfl

theorem idx232_def (l : ℕ) : idx232 l = idx23 l ++ [.neg 2] := rfl

theorem idx32_def (l : ℕ) :
    idx32 l = List.flatten (List.replicate l [.pos 3, .neg 2]) := rfl

theorem idx323_def (l : ℕ) : idx323 l = idx32 l ++ [.pos 3] := rfl

theorem idx23_zero : idx23 0 = [] := rfl
theorem idx32_zero : idx32 0 = [] := rfl

theorem idx23_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idx23 l := by
  intro hmem
  rcases List.mem_flatten.mp hmem with ⟨u, hu, hcu⟩
  rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
  rcases hcu with h | h <;> cases h

theorem idx232_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idx232 l := by
  simp only [idx232_def, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact idx23_not_mem_neg_one l h
  · cases h

theorem idx32_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idx32 l := by
  intro hmem
  rcases List.mem_flatten.mp hmem with ⟨u, hu, hcu⟩
  rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
  rcases hcu with h | h <;> cases h

theorem idx323_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idx323 l := by
  simp only [idx323_def, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact idx32_not_mem_neg_one l h
  · cases h

theorem weight_idx23 (l : ℕ) : SignedIndex.weight (idx23 l) = 5 * l := by
  induction l with
  | zero => simp [idx23_def]
  | succ l ih =>
    rw [idx23_def, List.replicate_succ, List.flatten_cons, SignedIndex.weight_append, ← idx23_def,
      ih, SignedIndex.weight_cons, SignedIndex.weight_cons, SignedIndex.weight_nil]
    have h1 : (SignedIndex.neg 2).abs = 2 := rfl
    have h2 : (SignedIndex.pos 3).abs = 3 := rfl
    rw [h1, h2]
    ring

theorem weight_idx232 (l : ℕ) : SignedIndex.weight (idx232 l) = 5 * l + 2 := by
  rw [idx232_def, SignedIndex.weight_append, weight_idx23, SignedIndex.weight_cons,
    SignedIndex.weight_nil]
  have h1 : (SignedIndex.neg 2).abs = 2 := rfl
  rw [h1]

theorem weight_idx32 (l : ℕ) : SignedIndex.weight (idx32 l) = 5 * l := by
  induction l with
  | zero => simp [idx32_def]
  | succ l ih =>
    rw [idx32_def, List.replicate_succ, List.flatten_cons, SignedIndex.weight_append, ← idx32_def,
      ih, SignedIndex.weight_cons, SignedIndex.weight_cons, SignedIndex.weight_nil]
    have h1 : (SignedIndex.pos 3).abs = 3 := rfl
    have h2 : (SignedIndex.neg 2).abs = 2 := rfl
    rw [h1, h2]
    ring

theorem weight_idx323 (l : ℕ) : SignedIndex.weight (idx323 l) = 5 * l + 3 := by
  rw [idx323_def, SignedIndex.weight_append, weight_idx32, SignedIndex.weight_cons,
    SignedIndex.weight_nil]
  have h1 : (SignedIndex.pos 3).abs = 3 := rfl
  rw [h1]

private lemma eulerSignProd_idx23 (l : ℕ) : eulerSignProd (idx23 l) = decide (Even l) := by
  induction l with
  | zero => simp [idx23_def]
  | succ l ih =>
    rw [idx23_def, List.replicate_succ, List.flatten_cons, eulerSignProd_append, ← idx23_def, ih]
    have h23 : eulerSignProd [.neg 2, .pos 3] = false := rfl
    rw [h23]
    by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

private lemma eulerSignProd_idx32 (l : ℕ) : eulerSignProd (idx32 l) = decide (Even l) := by
  induction l with
  | zero => simp [idx32_def]
  | succ l ih =>
    rw [idx32_def, List.replicate_succ, List.flatten_cons, eulerSignProd_append, ← idx32_def, ih]
    have h32 : eulerSignProd [.pos 3, .neg 2] = false := rfl
    rw [h32]
    by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

theorem eulerWord_idx23 (a l : ℕ) :
    eulerWord a (idx23 l) = pWord a (if Even l then 3 else 8) (5 * l) := by
  rw [eulerWord_eq_replicate_append, pWord_def]
  congr 1
  change eulerWord 0 (idx23 l) = pWord 0 (if Even l then 3 else 8) (5 * l)
  induction l with
  | zero => simp [idx23_zero, pWord_zero_right]
  | succ l ih =>
    rw [idx23_def, List.replicate_succ, List.flatten_cons, eulerWord_append, ← idx23_def,
      eulerSignProd_idx23, ih]
    have h23 : eulerWord 0 [.neg 2, .pos 3] = pWord 0 8 5 := by
      rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]
      decide
    rw [show 5 * (l + 1) = 5 + 5 * l by ring, pWord_add_right, h23]
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte, decide_true, Nat.even_add_one, not_true_eq_false]
      rw [show 8 + 5 = 13 by rfl, ← pWord_mod_ten 0 13 (5 * l)]
    · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.even_add_one,
        not_false_eq_true]
      rw [pWord_negateWord, show 8 + 5 = 13 by rfl, ← pWord_mod_ten 0 13 5]

theorem eulerWord_idx232 (a l : ℕ) :
    eulerWord a (idx232 l) = pWord a (if Even l then 8 else 3) (5 * l + 2) := by
  rw [eulerWord_eq_replicate_append, pWord_def]
  congr 1
  change eulerWord 0 (idx232 l) = pWord 0 (if Even l then 8 else 3) (5 * l + 2)
  rw [idx232_def, eulerWord_append, eulerWord_idx23]
  have hs : eulerSignProd [.neg 2] = false := rfl
  have hw2 : eulerWord 0 [.neg 2] = [.neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, hw2, pWord_negateWord]
  by_cases hl : Even l
  · simp only [hl, ↓reduceIte, pWord_add_right]
    have htail : pWord 0 (8 + 5 * l) 2 = [.neg, .zero] := by
      obtain ⟨m, rfl⟩ := hl
      rw [← pWord_mod_ten 0 (8 + 5 * (m + m)) 2, show (8 + 5 * (m + m)) % 10 = 8 by omega]
      decide
    rw [htail]
  · simp only [hl, ↓reduceIte, show (8 + 5 : ℕ) = 13 by rfl]
    rw [← pWord_mod_ten 0 13 (5 * l), show (13 : ℕ) % 10 = 3 by decide, pWord_add_right]
    have htail : pWord 0 (3 + 5 * l) 2 = [.neg, .zero] := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
      rw [hm, ← pWord_mod_ten 0 (3 + 5 * (2 * m + 1)) 2,
        show (3 + 5 * (2 * m + 1)) % 10 = 8 by omega]
      decide
    rw [htail]

theorem eulerWord_idx32 (a l : ℕ) :
    eulerWord a (idx32 l) = pWord a (if Even l then 0 else 5) (5 * l) := by
  rw [eulerWord_eq_replicate_append, pWord_def]
  congr 1
  change eulerWord 0 (idx32 l) = pWord 0 (if Even l then 0 else 5) (5 * l)
  induction l with
  | zero => simp [idx32_zero, pWord_zero_right]
  | succ l ih =>
    rw [idx32_def, List.replicate_succ, List.flatten_cons, eulerWord_append, ← idx32_def,
      eulerSignProd_idx32, ih]
    have h32 : eulerWord 0 [.pos 3, .neg 2] = pWord 0 5 5 := by
      rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]
      decide
    rw [show 5 * (l + 1) = 5 + 5 * l by ring, pWord_add_right, h32]
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte, decide_true, Nat.even_add_one, not_true_eq_false]
      rw [show 5 + 5 = 10 by rfl, ← pWord_mod_ten 0 10 (5 * l)]
    · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.even_add_one,
        not_false_eq_true]
      rw [pWord_negateWord, show 5 + 5 = 10 by rfl, ← pWord_mod_ten 0 10 5]

theorem eulerWord_idx323 (a l : ℕ) :
    eulerWord a (idx323 l) = pWord a (if Even l then 0 else 5) (5 * l + 3) := by
  rw [eulerWord_eq_replicate_append, pWord_def]
  congr 1
  change eulerWord 0 (idx323 l) = pWord 0 (if Even l then 0 else 5) (5 * l + 3)
  rw [idx323_def, eulerWord_append, eulerWord_idx32]
  have hs : eulerSignProd [.pos 3] = true := rfl
  have hw3 : eulerWord 0 [.pos 3] = [.pos, .zero, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [hs]
  simp only [↓reduceIte, hw3, pWord_add_right]
  by_cases hl : Even l
  · simp only [hl, ↓reduceIte]
    have htail : pWord 0 (0 + 5 * l) 3 = [.pos, .zero, .zero] := by
      obtain ⟨m, rfl⟩ := hl
      rw [← pWord_mod_ten 0 (0 + 5 * (m + m)) 3, show (0 + 5 * (m + m)) % 10 = 0 by omega]
      decide
    rw [htail]
  · simp only [hl, ↓reduceIte]
    have htail : pWord 0 (5 + 5 * l) 3 = [.pos, .zero, .zero] := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
      rw [hm, ← pWord_mod_ten 0 (5 + 5 * (2 * m + 1)) 3,
        show (5 + 5 * (2 * m + 1)) % 10 = 0 by omega]
      decide
    rw [htail]

theorem deriv_one_pWord {a s₀ N : ℕ} (hs₀ : IsValidStart s₀) (he : IsValidEnd (s₀ + N)) :
    motivicDeriv 1 (motivicIterInt .zero (pWord a s₀ N) .pos) = 0 := by
  have hex : ∃ s, SignedIndex.neg 1 ∉ s ∧ pWord a s₀ N = eulerWord a s := by
    rcases hs₀ with rfl | rfl | rfl | rfl <;> rcases he with he | he
    · refine ⟨idx32 (2 * (N / 10)), idx32_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx32]
      simp [show 5 * (2 * (N / 10)) = N by omega]
    · refine ⟨idx323 (2 * (N / 10)), idx323_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx323]
      simp [show 5 * (2 * (N / 10)) + 3 = N by omega]
    · refine ⟨idx232 (2 * (N / 10) + 1), idx232_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx232]
      have hodd : ¬ Even (2 * (N / 10) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 5 * (2 * (N / 10) + 1) + 2 = N by omega]
    · refine ⟨idx23 (2 * (N / 10)), idx23_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx23]
      simp [show 5 * (2 * (N / 10)) = N by omega]
    · refine ⟨idx32 (2 * (N / 10) + 1), idx32_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx32]
      have hodd : ¬ Even (2 * (N / 10) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 5 * (2 * (N / 10) + 1) = N by omega]
    · refine ⟨idx323 (2 * (N / 10) + 1), idx323_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx323]
      have hodd : ¬ Even (2 * (N / 10) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 5 * (2 * (N / 10) + 1) + 3 = N by omega]
    · refine ⟨idx232 (2 * (N / 10)), idx232_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx232]
      simp [show 5 * (2 * (N / 10)) + 2 = N by omega]
    · refine ⟨idx23 (2 * (N / 10) + 1), idx23_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idx23]
      have hodd : ¬ Even (2 * (N / 10) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 5 * (2 * (N / 10) + 1) = N by omega]
  rcases hex with ⟨s, hns, hweq⟩
  rw [hweq, ← motivicEulerSum_eq_iterInt]
  exact lem_D1 hns

end FamilyEncodings

section PeriodTenCuts

theorem cutLeft_pWord_of_le {a s₀ N p : ℕ} (hp : p ≤ a) :
    cutLeft .zero (pWord a s₀ N) .pos p = .zero := by
  rcases eq_or_ne p 0 with rfl | hpos
  · exact cutLeft_zero _ _ _
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hpos
    have hlt : p - 1 < (pWord a s₀ N).length := by rw [length_pWord]; omega
    rw [← Nat.sub_add_cancel hp1, cutLeft_succ_of_lt hlt, pWord_getElem_lt (by omega)]

theorem cutLeft_pWord_add {a s₀ N m : ℕ} (hs₀ : IsValidStart s₀) (hm : m ≤ N) :
    cutLeft .zero (pWord a s₀ N) .pos (a + m) = periodTenLetter (s₀ + m + 9) := by
  rcases eq_or_ne m 0 with rfl | hpos
  · rw [add_zero, cutLeft_pWord_of_le le_rfl, periodTenLetter_of_isValidStart hs₀]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hpos
    have hlt : a + m - 1 < (pWord a s₀ N).length := by rw [length_pWord]; omega
    rw [show a + m = (a + m - 1) + 1 by omega, cutLeft_succ_of_lt hlt,
      pWord_getElem_ge (by omega) (by omega),
      ← periodTenLetter_add_ten (s₀ + (a + m - 1 - a)),
      show s₀ + (a + m - 1 - a) + 10 = s₀ + m + 9 by omega]

theorem cutRight_pWord_add {a s₀ N r m : ℕ} (he : IsValidEnd (s₀ + N)) (hm : m + r ≤ N) :
    cutRight .zero (pWord a s₀ N) .pos r (a + m) = periodTenLetter (s₀ + m + r) := by
  rcases eq_or_lt_of_le hm with hEq | hLt
  · rw [cutRight_of_add_eq_length (by rw [length_pWord]; omega),
      show s₀ + m + r = s₀ + N by omega, periodTenLetter_of_isValidEnd he]
  · rw [cutRight_of_add_lt_length (by rw [length_pWord]; omega),
      pWord_getElem_ge (by omega) (by omega)]
    congr 1
    omega

theorem cutSub_pWord_add {a s₀ N r m : ℕ} (hm : m + r ≤ N) :
    cutSub (pWord a s₀ N) r (a + m) = pWord 0 (s₀ + m) r := by
  have hlen : (cutSub (pWord a s₀ N) r (a + m)).length = r :=
    length_cutSub_of_add_le (r := r) (p := a + m) (by rw [length_pWord]; omega)
  apply List.ext_getElem (by rw [hlen, length_pWord, zero_add])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  rw [pWord_getElem_ge (by omega) (by omega), pWord_getElem_ge (by omega) (by omega)]
  congr 1
  omega

theorem cutQuot_pWord_add_step {a s₀ N r m k : ℕ} (hm : m + k + r ≤ N)
    (heq : ∀ j < k, periodTenLetter (s₀ + m + j) = periodTenLetter (s₀ + m + j + r)) :
    cutQuot (pWord a s₀ N) r (a + m) = cutQuot (pWord a s₀ N) r (a + m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := ih (by omega) (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj))
    rw [hstep, show a + m + (k + 1) = a + m + k + 1 by omega]
    have hp : a + m + k + 1 + r ≤ (pWord a s₀ N).length := by rw [length_pWord]; omega
    have htake : (pWord a s₀ N).take (a + m + k + 1) =
        (pWord a s₀ N).take (a + m + k) ++ [(pWord a s₀ N)[a + m + k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hdrop : (pWord a s₀ N).drop (a + m + k + r) =
        (pWord a s₀ N)[a + m + k + r]'(by omega) :: (pWord a s₀ N).drop (a + m + k + 1 + r) := by
      rw [List.drop_eq_getElem_cons (by omega),
        show a + m + k + r + 1 = a + m + k + 1 + r by omega]
    have hel : (pWord a s₀ N)[a + m + k]'(by omega) =
        (pWord a s₀ N)[a + m + k + r]'(by omega) := by
      rw [pWord_getElem_ge (by omega) (by omega), pWord_getElem_ge (by omega) (by omega),
        show s₀ + (a + m + k - a) = s₀ + m + k by omega,
        show s₀ + (a + m + k + r - a) = s₀ + m + k + r by omega]
      exact heq k (Nat.lt_succ_self k)
    rw [cutQuot_def, cutQuot_def, htake, hdrop, hel, List.append_assoc, List.singleton_append]

theorem cutQuot_pWord_zero {a s₀ N r : ℕ} (hr : r ≤ N) :
    cutQuot (pWord a s₀ N) r a = pWord a (s₀ + r) (N - r) := by
  rw [cutQuot_def]
  have hleft : (pWord a s₀ N).take a = List.replicate a .zero := by
    apply List.ext_getElem (by simp [length_pWord])
    intro i hi1 _
    rw [List.getElem_take, pWord_getElem_lt (by simp [length_pWord] at hi1; omega),
      List.getElem_replicate]
  have hright : (pWord a s₀ N).drop (a + r) = pWord 0 (s₀ + r) (N - r) := by
    apply List.ext_getElem (by simp [length_pWord]; omega)
    intro i hi1 _
    rw [List.getElem_drop, pWord_getElem_ge (by omega) (by simp [length_pWord] at hi1; omega),
      pWord_getElem_ge (by omega) (by simp [length_pWord] at hi1; omega)]
    congr 1
    omega
  rw [hleft, hright, pWord_def, List.replicate_zero, List.nil_append, pWord_def]

theorem cutQuot_pWord_end {a s₀ N r : ℕ} (hr : r ≤ N) :
    cutQuot (pWord a s₀ N) r (a + (N - r)) = pWord a s₀ (N - r) := by
  rw [cutQuot_def, List.drop_of_length_le (by rw [length_pWord]; omega), List.append_nil]
  apply List.ext_getElem (by simp [length_pWord])
  intro i hi1 _
  have hi : i < a + (N - r) := by simp [length_pWord] at hi1; omega
  rw [List.getElem_take]
  by_cases hia : i < a
  · rw [pWord_getElem_lt hia, pWord_getElem_lt hia]
  · rw [pWord_getElem_ge (Nat.le_of_not_lt hia) (by omega),
      pWord_getElem_ge (Nat.le_of_not_lt hia) hi]

theorem pWord_cutSub_reverse {s₀ m m' r : ℕ} (hsum : (2 * s₀ + m + m' + r) % 10 = 4) :
    pWord 0 (s₀ + m') r = (pWord 0 (s₀ + m) r).reverse := by
  apply List.ext_getElem (by simp [length_pWord])
  intro j hj1 _
  have hjr : j < r := by simpa [length_pWord] using hj1
  rw [List.getElem_reverse, pWord_getElem_ge (by omega) (by omega),
    pWord_getElem_ge (by omega) (by rw [length_pWord]; omega)]
  refine periodTenLetter_eq_of_sum_mod_ten ?_
  have hlen : (pWord 0 (s₀ + m) r).length = r := by rw [length_pWord, zero_add]
  omega

theorem pWord_cutSub_negate_reverse {s₀ m m' r : ℕ} (hsum : (2 * s₀ + m + m' + r) % 10 = 9) :
    pWord 0 (s₀ + m') r = LevelTwoLetter.negateWord (pWord 0 (s₀ + m) r).reverse := by
  apply List.ext_getElem (by simp [length_pWord])
  intro j hj1 _
  have hjr : j < r := by simpa [length_pWord] using hj1
  simp only [LevelTwoLetter.negateWord_def, List.getElem_map, List.getElem_reverse]
  rw [pWord_getElem_ge (by omega) (by omega),
    pWord_getElem_ge (by omega) (by rw [length_pWord]; omega)]
  refine (periodTenLetter_negate_of_sum_mod_ten ?_).symm
  have hlen : (pWord 0 (s₀ + m) r).length = r := by rw [length_pWord, zero_add]
  omega

theorem pWord_cutSub_antisymm {s₀ m r : ℕ} (hsum : (2 * (s₀ + m) + r) % 10 = 9) :
    LevelTwoLetter.negateWord (pWord 0 (s₀ + m) r).reverse = pWord 0 (s₀ + m) r :=
  (pWord_cutSub_negate_reverse (s₀ := s₀) (m := m) (m' := m) (by omega)).symm

/-- Any cut starting inside the leading zero prefix (`p < a`) gives a term in `unramifiedTensor`
under the weight-induction hypothesis. -/
theorem pWord_cutTerm_lt_a_mem {a s₀ N r p : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hpa : p < a)
    (hp_le : p + r ≤ a + N)
    (ih : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos)) :
    cutTerm r .zero (pWord a s₀ N) .pos p ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  set w := pWord a s₀ N
  have hlen : w.length = a + N := length_pWord a s₀ N
  have hr_pos : 1 ≤ r := hodd.pos
  by_cases hle_a : p + r ≤ a
  · have hz : ∀ c ∈ cutSub w r p, c = .zero := by
      intro c hc
      rcases List.mem_iff_getElem.mp hc with ⟨j, hj, rfl⟩
      have hjr : j < r := by
        have hls : (cutSub w r p).length = r :=
          length_cutSub_of_add_le (r := r) (p := p) (by rw [hlen]; exact hp_le)
        omega
      simp only [cutSub_def, List.getElem_take, List.getElem_drop]
      exact pWord_getElem_lt (by omega)
    rw [cutTerm_eq_zero_of_all_zero hodd (by rw [hlen]; exact hp_le) hz]
    exact Submodule.zero_mem _
  · have ha_lt : a < p + r := Nat.lt_of_not_ge hle_a
    rcases eq_or_lt_of_le hp_le with hEq | hLt
    · have hquot_zero : motivicIterInt .zero (cutQuot w r p) .pos = 0 := by
        rw [cutQuot_def, List.drop_of_length_le (by rw [hlen]; omega), List.append_nil]
        have htake : w.take p = List.replicate p .zero := by
          apply List.ext_getElem (by simp [hlen]; omega)
          intro i hi1 _
          rw [List.getElem_take, pWord_getElem_lt (by simp [hlen] at hi1; omega),
            List.getElem_replicate]
        rw [htake]
        exact motivicIterInt_replicate_eq_zero (by omega : 1 ≤ p) LevelTwoLetter.isLevelOne_zero
      rw [cutTerm_def, hquot_zero, tmul_zero]
      exact Submodule.zero_mem _
    · set j := a - p
      set k := p + r - a
      have hj_pos : 1 ≤ j := by omega
      have hk_pos : 1 ≤ k := by omega
      have hjk : j + k = r := by omega
      have hk_lt : k < N := by omega
      have hr_right : cutRight .zero w .pos r p = periodTenLetter (s₀ + k) := by
        rw [cutRight_of_add_lt_length (by rw [hlen]; exact hLt),
          pWord_getElem_ge (by omega) hLt]
      by_cases hz : periodTenLetter (s₀ + k) = .zero
      · have hlr : cutLeft .zero w .pos p = cutRight .zero w .pos r p :=
          (cutLeft_pWord_of_le hpa.le).trans (hr_right.trans hz).symm
        rw [cutTerm_eq_zero_of_same_end hr_pos (by rw [hlen]; exact hp_le) hlr]
        exact Submodule.zero_mem _
      · have hsub_eq : cutSub w r p = pWord j s₀ k := by
          have hls : (cutSub w r p).length = r :=
            length_cutSub_of_add_le (r := r) (p := p) (by rw [hlen]; exact hp_le)
          apply List.ext_getElem (by rw [hls, length_pWord]; omega)
          intro i hi1 _
          have hir : i < r := hls ▸ hi1
          simp only [cutSub_def, List.getElem_take, List.getElem_drop]
          by_cases hij : i < j
          · rw [pWord_getElem_lt (by omega), pWord_getElem_lt hij]
          · rw [pWord_getElem_ge (by omega) (by omega), pWord_getElem_ge (by omega) (by omega)]
            congr 1
            omega
        have hquot_eq : cutQuot w r p = pWord (a - j) ((s₀ + k) % 10) (N - k) := by
          rw [cutQuot_def, pWord_mod_ten]
          have htake_len : (w.take p).length = p := by simp [hlen]; omega
          apply List.ext_getElem (by simp [hlen, length_pWord]; omega)
          intro i hi1 _
          have hi : i < a + N - r := by simp [hlen] at hi1; omega
          by_cases hip : i < p
          · rw [List.getElem_append_left (by rw [htake_len]; exact hip), List.getElem_take,
              pWord_getElem_lt (by omega), pWord_getElem_lt (by omega)]
          · rw [List.getElem_append_right (by rw [htake_len]; exact Nat.le_of_not_lt hip),
              List.getElem_drop]
            have hidx_lt : p + r + (i - p) < a + N := by omega
            have hge_aj : a - j ≤ i := by omega
            have hlt_ajN : i < a - j + (N - k) := by omega
            have hw_idx : w[p + r + (i - (w.take p).length)]'(by
                rw [hlen]; omega) = w[p + r + (i - p)]'(by rw [hlen]; exact hidx_lt) := by
              congr 1; omega
            rw [hw_idx, pWord_getElem_ge (by omega) hidx_lt, pWord_getElem_ge hge_aj hlt_ajN]
            congr 1
            omega
        have hs' : IsValidStart ((s₀ + k) % 10) := isValidStart_mod_ten hz
        have he' : IsValidEnd ((s₀ + k) % 10 + (N - k)) := by
          rw [isValidEnd_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s₀ + k + (N - k) = s₀ + N by omega]
          exact he
        have ihR := ih (a - j) ((s₀ + k) % 10) (N - k) hs' he' (by omega)
        have ihL : IsUnramified r
            (motivicIterInt .zero (pWord j s₀ k) (periodTenLetter (s₀ + k))) := by
          rcases (periodTenLetter_ne_zero_iff (s₀ + k)).mp hz with hk0 | hk0 | hk0 | hk0
          · have hpos : periodTenLetter (s₀ + k) = .pos := by simp [periodTenLetter_def, hk0]
            rw [hpos, show r = j + k by omega]
            exact ih j s₀ k hs₀ (Or.inl hk0) (by omega)
          · have hpos : periodTenLetter (s₀ + k) = .pos := by simp [periodTenLetter_def, hk0]
            rw [hpos, show r = j + k by omega]
            exact ih j s₀ k hs₀ (Or.inr hk0) (by omega)
          · have hneg : periodTenLetter (s₀ + k) = .neg := by simp [periodTenLetter_def, hk0]
            rw [hneg, motivicIterInt_zero_neg, pWord_negateWord, ← pWord_mod_ten,
              show r = j + k by omega]
            exact ih j ((s₀ + 5) % 10) k (isValidStart_add_five_mod_ten hs₀)
              (by
                rw [isValidEnd_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show s₀ + 5 + k = s₀ + k + 5 by omega]
                exact isValidEnd_add_five (Or.inl hk0))
              (by omega)
          · have hneg : periodTenLetter (s₀ + k) = .neg := by simp [periodTenLetter_def, hk0]
            rw [hneg, motivicIterInt_zero_neg, pWord_negateWord, ← pWord_mod_ten,
              show r = j + k by omega]
            exact ih j ((s₀ + 5) % 10) k (isValidStart_add_five_mod_ten hs₀)
              (by
                rw [isValidEnd_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show s₀ + 5 + k = s₀ + k + 5 by omega]
                exact isValidEnd_add_five (Or.inr hk0))
              (by omega)
        rw [cutTerm_def, cutLeft_pWord_of_le hpa.le, hr_right, hsub_eq, hquot_eq,
          show a + N - r = (a - j) + (N - k) by omega]
        exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR

/-- Helper to split a derivation cut sum into `p < a` (`lt_a`) and `m < N + 1 - r` (`ge_a`). -/
theorem pWord_deriv_sum_split {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hr : r < a + N)
    (ih : ∀ a' s₀' N', IsValidStart s₀' → IsValidEnd (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord a' s₀' N') .pos))
    (hge : r ≤ N →
      ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) ∈
        motivicEulerSumRing.unramifiedTensor r (a + N - r)) :
    motivicDeriv r (motivicIterInt .zero (pWord a s₀ N) .pos) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  rw [motivicDeriv_iterInt_eq_sum hodd, length_pWord]
  by_cases hrN : r ≤ N
  · rw [show a + N + 1 - r = a + (N + 1 - r) by omega, Finset.sum_range_add]
    refine Submodule.add_mem _ ?_ (hge hrN)
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hpa : p < a := Finset.mem_range.mp hp
    exact pWord_cutTerm_lt_a_mem hs₀ he hodd hr hpa (by omega) ih
  · refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hlt : p < a + N + 1 - r := Finset.mem_range.mp hp
    have hpa : p < a := by omega
    exact pWord_cutTerm_lt_a_mem hs₀ he hodd hr hpa (by omega) ih

theorem pWord_deriv_mod_nine {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hrN : r ≤ N) (hr9 : r % 10 = 9) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) = 0 := by
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
  refine cutTerm_eq_zero_of_same_end hodd.pos (by rw [length_pWord]; omega) ?_
  rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
    ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r)]
  congr 1
  omega

theorem pWord_deriv_mod_one {a s₀ N r : ℕ} (hs₀ : IsValidStart s₀)
    (he : IsValidEnd (s₀ + N)) (hodd : Odd r) (hrN : r ≤ N) (hr1 : r % 10 = 1) :
    ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord a s₀ N) .pos (a + m) = 0 := by
  set w := pWord a s₀ N
  have hlen : w.length = a + N := length_pWord a s₀ N
  let τ : ℕ → ℕ := fun m ↦ if (s₀ + m) % 10 = 1 ∨ (s₀ + m) % 10 = 6 then m + 1 else m - 1
  refine sum_range_eq_zero_of_pairing (N + 1 - r) (fun m ↦ cutTerm r .zero w .pos (a + m)) τ ?_
  intro m hm
  have hm_le : m + r ≤ N := by have := Finset.mem_range.mp hm; omega
  have ht10 : (s₀ + m) % 10 = 0 ∨ (s₀ + m) % 10 = 1 ∨ (s₀ + m) % 10 = 2 ∨
      (s₀ + m) % 10 = 3 ∨ (s₀ + m) % 10 = 4 ∨ (s₀ + m) % 10 = 5 ∨
      (s₀ + m) % 10 = 6 ∨ (s₀ + m) % 10 = 7 ∨ (s₀ + m) % 10 = 8 ∨ (s₀ + m) % 10 = 9 := by omega
  rcases ht10 with ht | ht | ht | ht | ht | ht | ht | ht | ht | ht
  · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
    rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
      ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
      show (s₀ + m + 9) % 10 = 9 by omega, show (s₀ + m + r) % 10 = 1 by omega]
    decide
  · have hm_lt : m + 1 + r ≤ N := by
      have hne : m + r ≠ N := by
        intro hEq
        have hEnd := he
        rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at hEnd
        omega
      omega
    have hτm : τ m = m + 1 := by simp only [τ, ht, true_or, ↓reduceIte]
    have hτm' : τ (m + 1) = m := by
      simp only [τ, show (s₀ + (m + 1)) % 10 ≠ 1 by omega,
        show (s₀ + (m + 1)) % 10 ≠ 6 by omega, or_self, ↓reduceIte]
      omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hτm', ?_⟩
    rw [hτm]
    refine cutTerm_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · rw [show a + (m + 1) = a + m + 1 by omega]
      refine cutQuot_pWord_add_step hm_lt fun j hj ↦ ?_
      rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
        ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 2 by omega]
      decide
    · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + (m + 1) + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + (m + 1) + 9) % 10 = 1 by omega, show (s₀ + m + r) % 10 = 2 by omega]
      decide
    · rw [cutRight_pWord_add he hm_lt, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + (m + 1) + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
        show (s₀ + (m + 1) + r) % 10 = 3 by omega, show (s₀ + m + 9) % 10 = 0 by omega]
      decide
    · rw [cutSub_pWord_add hm_le, cutSub_pWord_add hm_lt]
      exact pWord_cutSub_reverse (by omega)
  · have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
    have hτm : τ m = m - 1 := by
      simp only [τ, show (s₀ + m) % 10 ≠ 1 by omega, show (s₀ + m) % 10 ≠ 6 by omega,
        or_self, ↓reduceIte]
    have hτm' : τ (m - 1) = m := by
      simp only [τ, show (s₀ + (m - 1)) % 10 = 1 by omega, true_or, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hτm', ?_⟩
    rw [hτm, add_comm]
    refine cutTerm_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · rw [show a + m = a + (m - 1) + 1 by omega]
      refine cutQuot_pWord_add_step (by omega) fun j hj ↦ ?_
      rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
        ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
        show (s₀ + (m - 1)) % 10 = 1 by omega, show (s₀ + (m - 1) + r) % 10 = 2 by omega]
      decide
    · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
        show (s₀ + m + 9) % 10 = 1 by omega, show (s₀ + (m - 1) + r) % 10 = 2 by omega]
      decide
    · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + (m - 1) + 9),
        show (s₀ + m + r) % 10 = 3 by omega, show (s₀ + (m - 1) + 9) % 10 = 0 by omega]
      decide
    · rw [cutSub_pWord_add hm_le, cutSub_pWord_add (m := m - 1) (by omega)]
      exact pWord_cutSub_reverse (by omega)
  · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
    rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
      ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
      show (s₀ + m + 9) % 10 = 2 by omega, show (s₀ + m + r) % 10 = 4 by omega]
    decide
  · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
    · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
        show (s₀ + m + r) % 10 = 5 by omega, show (s₀ + m + 9) % 10 = 3 by omega]
      decide
    · rw [cutSub_pWord_add hm_le]
      exact pWord_cutSub_antisymm (by omega)
  · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
    rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
      ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
      show (s₀ + m + 9) % 10 = 4 by omega, show (s₀ + m + r) % 10 = 6 by omega]
    decide
  · have hm_lt : m + 1 + r ≤ N := by
      have hne : m + r ≠ N := by
        intro hEq
        have hEnd := he
        rw [isValidEnd_iff, show s₀ + N = s₀ + m + r by omega] at hEnd
        omega
      omega
    have hτm : τ m = m + 1 := by simp only [τ, ht, or_true, ↓reduceIte]
    have hτm' : τ (m + 1) = m := by
      simp only [τ, show (s₀ + (m + 1)) % 10 ≠ 1 by omega,
        show (s₀ + (m + 1)) % 10 ≠ 6 by omega, or_self, ↓reduceIte]
      omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hτm', ?_⟩
    rw [hτm]
    refine cutTerm_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · rw [show a + (m + 1) = a + m + 1 by omega]
      refine cutQuot_pWord_add_step hm_lt fun j hj ↦ ?_
      rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + m),
        ← periodTenLetter_mod_ten (s₀ + m + r), ht, show (s₀ + m + r) % 10 = 7 by omega]
      decide
    · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
        ← periodTenLetter_mod_ten (s₀ + (m + 1) + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
        show (s₀ + (m + 1) + 9) % 10 = 6 by omega, show (s₀ + m + r) % 10 = 7 by omega]
      decide
    · rw [cutRight_pWord_add he hm_lt, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + (m + 1) + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
        show (s₀ + (m + 1) + r) % 10 = 8 by omega, show (s₀ + m + 9) % 10 = 5 by omega]
      decide
    · rw [cutSub_pWord_add hm_le, cutSub_pWord_add hm_lt]
      exact pWord_cutSub_reverse (by omega)
  · have hm1 : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      rcases hs₀ with rfl | rfl | rfl | rfl <;> omega
    have hτm : τ m = m - 1 := by
      simp only [τ, show (s₀ + m) % 10 ≠ 1 by omega, show (s₀ + m) % 10 ≠ 6 by omega,
        or_self, ↓reduceIte]
    have hτm' : τ (m - 1) = m := by
      simp only [τ, show (s₀ + (m - 1)) % 10 = 6 by omega, or_true, ↓reduceIte]; omega
    refine Or.inr ⟨Finset.mem_range.mpr (by omega), by rw [hτm]; exact hτm', ?_⟩
    rw [hτm, add_comm]
    refine cutTerm_add_eq_zero_of_reverse hodd (by rw [hlen]; omega) ?_ ?_ ?_ ?_
    · rw [show a + m = a + (m - 1) + 1 by omega]
      refine cutQuot_pWord_add_step (by omega) fun j hj ↦ ?_
      rw [Nat.lt_one_iff.mp hj, add_zero, ← periodTenLetter_mod_ten (s₀ + (m - 1)),
        ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
        show (s₀ + (m - 1)) % 10 = 6 by omega, show (s₀ + (m - 1) + r) % 10 = 7 by omega]
      decide
    · rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + (m - 1) + r),
        show (s₀ + m + 9) % 10 = 6 by omega, show (s₀ + (m - 1) + r) % 10 = 7 by omega]
      decide
    · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + (m - 1) + 9),
        show (s₀ + m + r) % 10 = 8 by omega, show (s₀ + (m - 1) + 9) % 10 = 5 by omega]
      decide
    · rw [cutSub_pWord_add hm_le, cutSub_pWord_add (m := m - 1) (by omega)]
      exact pWord_cutSub_reverse (by omega)
  · refine Or.inl (cutTerm_eq_zero_of_same_end hodd.pos (by rw [hlen]; omega) ?_)
    rw [cutLeft_pWord_add hs₀ (by omega), cutRight_pWord_add he hm_le,
      ← periodTenLetter_mod_ten (s₀ + m + 9), ← periodTenLetter_mod_ten (s₀ + m + r),
      show (s₀ + m + 9) % 10 = 7 by omega, show (s₀ + m + r) % 10 = 9 by omega]
    decide
  · refine Or.inl (cutTerm_eq_zero_of_antisymm hodd (by rw [hlen]; omega) ?_ ?_)
    · rw [cutRight_pWord_add he hm_le, cutLeft_pWord_add hs₀ (by omega),
        ← periodTenLetter_mod_ten (s₀ + m + r), ← periodTenLetter_mod_ten (s₀ + m + 9),
        show (s₀ + m + r) % 10 = 0 by omega, show (s₀ + m + 9) % 10 = 8 by omega]
      decide
    · rw [cutSub_pWord_add hm_le]
      exact pWord_cutSub_antisymm (by omega)

end PeriodTenCuts

end Papers.arxiv_2309_06925
