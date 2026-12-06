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
# Sections 5--6: Period-6 Words for $\{1, \overline{2}\}$ Families (`arXiv:2309.06925v1`)

This module develops the unified period-6 word encoding `pWord6 a s₀ N` covering all four
alternating $\{1, \overline{2}\}$ families of Theorem 1.2 (`thm:bar21Motivic`) and Theorem 1.6
(`thm:bar21bar2Motivic`) in Ce Xu and Jianqiang Zhao, *On some unramified families of motivic
Euler sums* (`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.periodSixLetter`, `Papers.arxiv_2309_06925.pWord6`,
  `Papers.arxiv_2309_06925.IsValidStart6`, `Papers.arxiv_2309_06925.IsValidEnd6`: period-6
  word encoding of $\{\overline{2}, 1\}$ and $\{1, \overline{2}\}$ families.
- `Papers.arxiv_2309_06925.idxBar21`, `Papers.arxiv_2309_06925.idxBar21Bar2`,
  `Papers.arxiv_2309_06925.idxOneBar2`, `Papers.arxiv_2309_06925.idxOneBar2One`: index
  compositions for $\{\overline{2}, 1\}_\ell$, $(\{\overline{2}, 1\}_\ell, \overline{2})$,
  $\{1, \overline{2}\}_\ell$, and $(\{1, \overline{2}\}_\ell, 1)$.
- `Papers.arxiv_2309_06925.deriv_one_pWord6`, `Papers.arxiv_2309_06925.pWord6_deriv_sum_split`:
  $D_1$-vanishing and leading-zero cut splitting for `pWord6`.

## Source correspondence

Corresponds to Section 1 and Sections 5--6 of `main.tex`
(`arXiv:2309.06925v1`):
- Theorem 1.2 (`\label{thm:bar21Motivic}`) and Theorem 1.6 (`\label{thm:bar21bar2Motivic}`):
  `idxBar21`, `idxBar21Bar2`, `idxOneBar2`, `idxOneBar2One`, `pWord6`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section PeriodSixWords

/-- The period-6 letter sequence encoding all alternating $\{1, \overline{2}\}$ and
$\{\overline{2}, 1\}$ families: $+1$ at residues $0, 1 \pmod{6}$, $-1$ at residues
$3, 4 \pmod{6}$, and $0$ elsewhere. -/
def periodSixLetter (k : ℕ) : LevelTwoLetter :=
  match k % 6 with
  | 0 | 1 => .pos
  | 3 | 4 => .neg
  | _ => .zero

/-- Valid starting residues $s_0 \in \{0, 1, 3, 4\}$ for period-6 slices. -/
def IsValidStart6 (s₀ : ℕ) : Prop :=
  s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 3 ∨ s₀ = 4

/-- Valid right-endpoint residues $e \equiv 0, 1 \pmod{6}$ (where `periodSixLetter e = .pos`). -/
def IsValidEnd6 (e : ℕ) : Prop :=
  e % 6 = 0 ∨ e % 6 = 1

/-- Unified level-two word $0^a \cdot P_6[s_0, \dots, s_0 + N - 1]$ for all alternating
$\{1, \overline{2}\}$ compositions. -/
def pWord6 (a s₀ N : ℕ) : List LevelTwoLetter :=
  List.replicate a .zero ++ List.ofFn (fun i : Fin N ↦ periodSixLetter (s₀ + i))

theorem periodSixLetter_def (k : ℕ) :
    periodSixLetter k = match k % 6 with | 0 | 1 => .pos | 3 | 4 => .neg | _ => .zero := rfl

theorem pWord6_def (a s₀ N : ℕ) :
    pWord6 a s₀ N =
      List.replicate a .zero ++ List.ofFn (fun i : Fin N ↦ periodSixLetter (s₀ + i)) := rfl

theorem isValidStart6_iff (s₀ : ℕ) :
    IsValidStart6 s₀ ↔ s₀ = 0 ∨ s₀ = 1 ∨ s₀ = 3 ∨ s₀ = 4 := Iff.rfl

theorem isValidEnd6_iff (e : ℕ) :
    IsValidEnd6 e ↔ e % 6 = 0 ∨ e % 6 = 1 := Iff.rfl

theorem periodSixLetter_mod_six (k : ℕ) :
    periodSixLetter (k % 6) = periodSixLetter k := by
  simp only [periodSixLetter_def, Nat.mod_mod]

theorem periodSixLetter_add_six (k : ℕ) :
    periodSixLetter (k + 6) = periodSixLetter k := by
  simp only [periodSixLetter_def, Nat.add_mod_right]

theorem periodSixLetter_add_three (k : ℕ) :
    periodSixLetter (k + 3) = (periodSixLetter k).negate := by
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
      k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with h | h | h | h | h | h <;>
    simp [periodSixLetter_def, show (k + 3) % 6 = (k % 6 + 3) % 6 by omega, h]

theorem periodSixLetter_eq_of_sum_mod_six {a b : ℕ} (h : (a + b) % 6 = 1) :
    periodSixLetter a = periodSixLetter b := by
  have ha : a % 6 < 6 := Nat.mod_lt a (by decide)
  have hb : b % 6 < 6 := Nat.mod_lt b (by decide)
  have hab : (a % 6 + b % 6) % 6 = 1 := by omega
  rcases (by omega : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨
      a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5) with h0 | h0 | h0 | h0 | h0 | h0 <;>
    simp [periodSixLetter_def, h0, show b % 6 = (7 - a % 6) % 6 by omega]

theorem periodSixLetter_negate_of_sum_mod_six {a b : ℕ} (h : (a + b) % 6 = 4) :
    (periodSixLetter a).negate = periodSixLetter b := by
  rw [← periodSixLetter_add_three]
  exact periodSixLetter_eq_of_sum_mod_six (by omega)

theorem periodSixLetter_ne_zero_iff (k : ℕ) :
    periodSixLetter k ≠ .zero ↔ k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 3 ∨ k % 6 = 4 := by
  rcases (by omega : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨
      k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5) with h | h | h | h | h | h <;>
    simp [periodSixLetter_def, h]

theorem periodSixLetter_of_isValidEnd6 {e : ℕ} (he : IsValidEnd6 e) :
    periodSixLetter e = .pos := by
  rcases he with h | h <;> simp [periodSixLetter_def, h]

theorem isValidStart6_mod_six {k : ℕ} (h : periodSixLetter k ≠ .zero) :
    IsValidStart6 (k % 6) := by
  rw [periodSixLetter_ne_zero_iff] at h
  exact h

theorem isValidStart6_add_three_mod_six {s₀ : ℕ} (hs : IsValidStart6 s₀) :
    IsValidStart6 ((s₀ + 3) % 6) := by
  rcases hs with rfl | rfl | rfl | rfl <;> simp [isValidStart6_iff]

theorem isValidEnd6_add_three {e : ℕ} (he : e % 6 = 3 ∨ e % 6 = 4) :
    IsValidEnd6 (e + 3) := by
  rcases he with h | h <;>
    simp [isValidEnd6_iff, show (e + 3) % 6 = (e % 6 + 3) % 6 by omega, h]

theorem length_pWord6 (a s₀ N : ℕ) : (pWord6 a s₀ N).length = a + N := by
  simp [pWord6_def]

theorem pWord6_getElem_lt {a s₀ N i : ℕ} (hi : i < a) :
    (pWord6 a s₀ N)[i]'(by rw [length_pWord6]; omega) = .zero := by
  simp only [pWord6_def]
  rw [List.getElem_append_left (by simp [hi]), List.getElem_replicate]

theorem pWord6_getElem_ge {a s₀ N i : ℕ} (hia : a ≤ i) (hiN : i < a + N) :
    (pWord6 a s₀ N)[i]'(by rw [length_pWord6]; exact hiN) = periodSixLetter (s₀ + (i - a)) := by
  simp only [pWord6_def]
  rw [List.getElem_append_right (by simp [hia])]
  simp

theorem pWord6_zero_right (a s₀ : ℕ) : pWord6 a s₀ 0 = List.replicate a .zero := by
  simp [pWord6_def]

theorem pWord6_mod_six (a s₀ N : ℕ) : pWord6 a (s₀ % 6) N = pWord6 a s₀ N := by
  apply List.ext_getElem (by rw [length_pWord6, length_pWord6])
  intro i hi1 _
  have hi : i < a + N := by rwa [length_pWord6] at hi1
  by_cases hia : i < a
  · rw [pWord6_getElem_lt hia, pWord6_getElem_lt hia]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rw [pWord6_getElem_ge hge hi, pWord6_getElem_ge hge hi, ← periodSixLetter_mod_six,
      ← periodSixLetter_mod_six (s₀ + (i - a)), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem pWord6_negateWord (a s₀ N : ℕ) :
    LevelTwoLetter.negateWord (pWord6 a s₀ N) = pWord6 a (s₀ + 3) N := by
  apply List.ext_getElem (by rw [LevelTwoLetter.length_negateWord, length_pWord6, length_pWord6])
  intro i hi1 _
  have hi : i < a + N := by rwa [LevelTwoLetter.length_negateWord, length_pWord6] at hi1
  simp only [LevelTwoLetter.negateWord_def, List.getElem_map]
  by_cases hia : i < a
  · rw [pWord6_getElem_lt hia, pWord6_getElem_lt hia, LevelTwoLetter.negate_zero]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rw [pWord6_getElem_ge hge hi, pWord6_getElem_ge hge hi,
      show s₀ + 3 + (i - a) = (s₀ + (i - a)) + 3 by omega, periodSixLetter_add_three]

theorem pWord6_add_right (a s₀ N₁ N₂ : ℕ) :
    pWord6 a s₀ (N₁ + N₂) = pWord6 a s₀ N₁ ++ pWord6 0 (s₀ + N₁) N₂ := by
  apply List.ext_getElem (by simp [length_pWord6]; omega)
  intro i hi1 _
  have hi : i < a + (N₁ + N₂) := by rwa [length_pWord6] at hi1
  by_cases hia : i < a
  · rw [pWord6_getElem_lt hia, List.getElem_append_left (by rw [length_pWord6]; omega),
      pWord6_getElem_lt hia]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    by_cases hi1' : i < a + N₁
    · rw [pWord6_getElem_ge hge hi, List.getElem_append_left (by rw [length_pWord6]; exact hi1'),
        pWord6_getElem_ge hge hi1']
    · have hge1 : a + N₁ ≤ i := Nat.le_of_not_lt hi1'
      have hlen1 : (pWord6 a s₀ N₁).length = a + N₁ := length_pWord6 a s₀ N₁
      rw [pWord6_getElem_ge hge hi, List.getElem_append_right (by rw [hlen1]; exact hge1)]
      have hidx : (pWord6 0 (s₀ + N₁) N₂)[i - (pWord6 a s₀ N₁).length]'(by
          rw [hlen1, length_pWord6]; omega) =
          (pWord6 0 (s₀ + N₁) N₂)[i - (a + N₁)]'(by rw [length_pWord6]; omega) := by
        congr 1; rw [hlen1]
      rw [hidx, pWord6_getElem_ge (by omega) (by omega)]
      congr 1
      omega

theorem pWord6_cons_zero_of_mod {a s₀ N : ℕ} (hN : 1 ≤ N) (hz : periodSixLetter s₀ = .zero) :
    pWord6 a s₀ N = pWord6 (a + 1) ((s₀ + 1) % 6) (N - 1) := by
  rw [pWord6_mod_six]
  apply List.ext_getElem (by rw [length_pWord6, length_pWord6]; omega)
  intro i hi1 _
  have hi : i < a + N := by rwa [length_pWord6] at hi1
  by_cases hia : i < a
  · rw [pWord6_getElem_lt hia, pWord6_getElem_lt (by omega)]
  · have hge : a ≤ i := Nat.le_of_not_lt hia
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [pWord6_getElem_ge le_rfl hi, pWord6_getElem_lt (by omega), Nat.sub_self, add_zero, hz]
    · rw [pWord6_getElem_ge hge hi, pWord6_getElem_ge (by omega) (by omega)]
      congr 1
      omega

end PeriodSixWords

section FamilyEncodings

/-- The repeated $\{\overline{2}, 1\}_\ell$ signed-index composition. -/
def idxBar21 (l : ℕ) : List SignedIndex :=
  List.flatten (List.replicate l [.neg 2, .pos 1])

/-- The composition $(\{\overline{2}, 1\}_\ell, \overline{2})$. -/
def idxBar21Bar2 (l : ℕ) : List SignedIndex :=
  idxBar21 l ++ [.neg 2]

/-- The repeated $\{1, \overline{2}\}_\ell$ signed-index composition. -/
def idxOneBar2 (l : ℕ) : List SignedIndex :=
  List.flatten (List.replicate l [.pos 1, .neg 2])

/-- The composition $(\{1, \overline{2}\}_\ell, 1)$. -/
def idxOneBar2One (l : ℕ) : List SignedIndex :=
  idxOneBar2 l ++ [.pos 1]

theorem idxBar21_def (l : ℕ) :
    idxBar21 l = List.flatten (List.replicate l [.neg 2, .pos 1]) := rfl

theorem idxBar21Bar2_def (l : ℕ) : idxBar21Bar2 l = idxBar21 l ++ [.neg 2] := rfl

theorem idxOneBar2_def (l : ℕ) :
    idxOneBar2 l = List.flatten (List.replicate l [.pos 1, .neg 2]) := rfl

theorem idxOneBar2One_def (l : ℕ) : idxOneBar2One l = idxOneBar2 l ++ [.pos 1] := rfl

theorem idxBar21_zero : idxBar21 0 = [] := rfl
theorem idxOneBar2_zero : idxOneBar2 0 = [] := rfl

theorem idxBar21_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idxBar21 l := by
  intro hmem
  rcases List.mem_flatten.mp hmem with ⟨u, hu, hcu⟩
  rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
  rcases hcu with h | h <;> cases h

theorem idxBar21Bar2_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idxBar21Bar2 l := by
  simp only [idxBar21Bar2_def, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact idxBar21_not_mem_neg_one l h
  · cases h

theorem idxOneBar2_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idxOneBar2 l := by
  intro hmem
  rcases List.mem_flatten.mp hmem with ⟨u, hu, hcu⟩
  rcases List.mem_replicate.mp hu with ⟨_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcu
  rcases hcu with h | h <;> cases h

theorem idxOneBar2One_not_mem_neg_one (l : ℕ) : SignedIndex.neg 1 ∉ idxOneBar2One l := by
  simp only [idxOneBar2One_def, List.mem_append, List.mem_singleton]
  rintro (h | h)
  · exact idxOneBar2_not_mem_neg_one l h
  · cases h

theorem weight_idxBar21 (l : ℕ) : SignedIndex.weight (idxBar21 l) = 3 * l := by
  induction l with
  | zero => simp [idxBar21_def]
  | succ l ih =>
    rw [idxBar21_def, List.replicate_succ, List.flatten_cons, SignedIndex.weight_append,
      ← idxBar21_def, ih, SignedIndex.weight_cons, SignedIndex.weight_cons, SignedIndex.weight_nil]
    have h1 : (SignedIndex.neg 2).abs = 2 := rfl
    have h2 : (SignedIndex.pos 1).abs = 1 := rfl
    rw [h1, h2]
    ring

theorem weight_idxBar21Bar2 (l : ℕ) : SignedIndex.weight (idxBar21Bar2 l) = 3 * l + 2 := by
  rw [idxBar21Bar2_def, SignedIndex.weight_append, weight_idxBar21, SignedIndex.weight_cons,
    SignedIndex.weight_nil]
  have h1 : (SignedIndex.neg 2).abs = 2 := rfl
  rw [h1]

theorem weight_idxOneBar2 (l : ℕ) : SignedIndex.weight (idxOneBar2 l) = 3 * l := by
  induction l with
  | zero => simp [idxOneBar2_def]
  | succ l ih =>
    rw [idxOneBar2_def, List.replicate_succ, List.flatten_cons, SignedIndex.weight_append,
      ← idxOneBar2_def, ih, SignedIndex.weight_cons, SignedIndex.weight_cons,
      SignedIndex.weight_nil]
    have h1 : (SignedIndex.pos 1).abs = 1 := rfl
    have h2 : (SignedIndex.neg 2).abs = 2 := rfl
    rw [h1, h2]
    ring

theorem weight_idxOneBar2One (l : ℕ) : SignedIndex.weight (idxOneBar2One l) = 3 * l + 1 := by
  rw [idxOneBar2One_def, SignedIndex.weight_append, weight_idxOneBar2, SignedIndex.weight_cons,
    SignedIndex.weight_nil]
  have h1 : (SignedIndex.pos 1).abs = 1 := rfl
  rw [h1]

private lemma eulerSignProd_idxBar21 (l : ℕ) : eulerSignProd (idxBar21 l) = decide (Even l) := by
  induction l with
  | zero => simp [idxBar21_def]
  | succ l ih =>
    rw [idxBar21_def, List.replicate_succ, List.flatten_cons, eulerSignProd_append,
      ← idxBar21_def, ih]
    have h21 : eulerSignProd [.neg 2, .pos 1] = false := rfl
    rw [h21]
    by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

private lemma eulerSignProd_idxOneBar2 (l : ℕ) :
    eulerSignProd (idxOneBar2 l) = decide (Even l) := by
  induction l with
  | zero => simp [idxOneBar2_def]
  | succ l ih =>
    rw [idxOneBar2_def, List.replicate_succ, List.flatten_cons, eulerSignProd_append,
      ← idxOneBar2_def, ih]
    have h12 : eulerSignProd [.pos 1, .neg 2] = false := rfl
    rw [h12]
    by_cases hl : Even l <;> simp [hl, Nat.even_add_one]

theorem eulerWord_idxBar21 (a l : ℕ) :
    eulerWord a (idxBar21 l) = pWord6 a (if Even l then 1 else 4) (3 * l) := by
  rw [eulerWord_eq_replicate_append, pWord6_def]
  congr 1
  change eulerWord 0 (idxBar21 l) = pWord6 0 (if Even l then 1 else 4) (3 * l)
  induction l with
  | zero => simp [idxBar21_zero, pWord6_zero_right]
  | succ l ih =>
    rw [idxBar21_def, List.replicate_succ, List.flatten_cons, eulerWord_append,
      ← idxBar21_def, eulerSignProd_idxBar21, ih]
    have h21 : eulerWord 0 [.neg 2, .pos 1] = pWord6 0 4 3 := by
      rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]
      decide
    rw [show 3 * (l + 1) = 3 + 3 * l by ring, pWord6_add_right, h21]
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte, decide_true, Nat.even_add_one, not_true_eq_false]
      rw [show 4 + 3 = 7 by rfl, ← pWord6_mod_six 0 7 (3 * l)]
    · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.even_add_one,
        not_false_eq_true]
      rw [pWord6_negateWord, show 4 + 3 = 7 by rfl, ← pWord6_mod_six 0 7 3]

theorem eulerWord_idxBar21Bar2 (a l : ℕ) :
    eulerWord a (idxBar21Bar2 l) = pWord6 a (if Even l then 4 else 1) (3 * l + 2) := by
  rw [eulerWord_eq_replicate_append, pWord6_def]
  congr 1
  change eulerWord 0 (idxBar21Bar2 l) = pWord6 0 (if Even l then 4 else 1) (3 * l + 2)
  rw [idxBar21Bar2_def, eulerWord_append, eulerWord_idxBar21]
  have hs : eulerSignProd [.neg 2] = false := rfl
  have hw2 : eulerWord 0 [.neg 2] = [.neg, .zero] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  simp only [hs, Bool.false_eq_true, ↓reduceIte, hw2, pWord6_negateWord]
  by_cases hl : Even l
  · simp only [hl, ↓reduceIte, pWord6_add_right]
    have htail : pWord6 0 (4 + 3 * l) 2 = [.neg, .zero] := by
      obtain ⟨m, rfl⟩ := hl
      rw [← pWord6_mod_six 0 (4 + 3 * (m + m)) 2, show (4 + 3 * (m + m)) % 6 = 4 by omega]
      decide
    rw [htail]
  · simp only [hl, ↓reduceIte, show (4 + 3 : ℕ) = 7 by rfl]
    rw [← pWord6_mod_six 0 7 (3 * l), show (7 : ℕ) % 6 = 1 by decide, pWord6_add_right]
    have htail : pWord6 0 (1 + 3 * l) 2 = [.neg, .zero] := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
      rw [hm, ← pWord6_mod_six 0 (1 + 3 * (2 * m + 1)) 2,
        show (1 + 3 * (2 * m + 1)) % 6 = 4 by omega]
      decide
    rw [htail]

theorem eulerWord_idxOneBar2 (a l : ℕ) :
    eulerWord a (idxOneBar2 l) = pWord6 a (if Even l then 0 else 3) (3 * l) := by
  rw [eulerWord_eq_replicate_append, pWord6_def]
  congr 1
  change eulerWord 0 (idxOneBar2 l) = pWord6 0 (if Even l then 0 else 3) (3 * l)
  induction l with
  | zero => simp [idxOneBar2_zero, pWord6_zero_right]
  | succ l ih =>
    rw [idxOneBar2_def, List.replicate_succ, List.flatten_cons, eulerWord_append,
      ← idxOneBar2_def, eulerSignProd_idxOneBar2, ih]
    have h12 : eulerWord 0 [.pos 1, .neg 2] = pWord6 0 3 3 := by
      rw [eulerWord_zero_cons, eulerWord_zero_cons, eulerWord_zero_nil]
      decide
    rw [show 3 * (l + 1) = 3 + 3 * l by ring, pWord6_add_right, h12]
    by_cases hl : Even l
    · simp only [hl, ↓reduceIte, decide_true, Nat.even_add_one, not_true_eq_false]
      rw [show 3 + 3 = 6 by rfl, ← pWord6_mod_six 0 6 (3 * l)]
    · simp only [hl, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.even_add_one,
        not_false_eq_true]
      rw [pWord6_negateWord, show 3 + 3 = 6 by rfl, ← pWord6_mod_six 0 6 3]

theorem eulerWord_idxOneBar2One (a l : ℕ) :
    eulerWord a (idxOneBar2One l) = pWord6 a (if Even l then 0 else 3) (3 * l + 1) := by
  rw [eulerWord_eq_replicate_append, pWord6_def]
  congr 1
  change eulerWord 0 (idxOneBar2One l) = pWord6 0 (if Even l then 0 else 3) (3 * l + 1)
  rw [idxOneBar2One_def, eulerWord_append, eulerWord_idxOneBar2]
  have hs : eulerSignProd [.pos 1] = true := rfl
  have hw1 : eulerWord 0 [.pos 1] = [.pos] := by
    rw [eulerWord_zero_cons, eulerWord_zero_nil]; rfl
  rw [hs]
  simp only [↓reduceIte, hw1, pWord6_add_right]
  by_cases hl : Even l
  · simp only [hl, ↓reduceIte]
    have htail : pWord6 0 (0 + 3 * l) 1 = [.pos] := by
      obtain ⟨m, rfl⟩ := hl
      rw [← pWord6_mod_six 0 (0 + 3 * (m + m)) 1, show (0 + 3 * (m + m)) % 6 = 0 by omega]
      decide
    rw [htail]
  · simp only [hl, ↓reduceIte]
    have htail : pWord6 0 (3 + 3 * l) 1 = [.pos] := by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hl
      rw [hm, ← pWord6_mod_six 0 (3 + 3 * (2 * m + 1)) 1,
        show (3 + 3 * (2 * m + 1)) % 6 = 0 by omega]
      decide
    rw [htail]

theorem deriv_one_pWord6 {a s₀ N : ℕ} (hs₀ : IsValidStart6 s₀) (he : IsValidEnd6 (s₀ + N)) :
    motivicDeriv 1 (motivicIterInt .zero (pWord6 a s₀ N) .pos) = 0 := by
  have hex : ∃ s, SignedIndex.neg 1 ∉ s ∧ pWord6 a s₀ N = eulerWord a s := by
    rcases hs₀ with rfl | rfl | rfl | rfl <;> rcases he with he | he
    · refine ⟨idxOneBar2 (2 * (N / 6)), idxOneBar2_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxOneBar2]
      simp [show 3 * (2 * (N / 6)) = N by omega]
    · refine ⟨idxOneBar2One (2 * (N / 6)), idxOneBar2One_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxOneBar2One]
      simp [show 3 * (2 * (N / 6)) + 1 = N by omega]
    · refine ⟨idxBar21Bar2 (2 * (N / 6) + 1), idxBar21Bar2_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxBar21Bar2]
      have hodd : ¬ Even (2 * (N / 6) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 3 * (2 * (N / 6) + 1) + 2 = N by omega]
    · refine ⟨idxBar21 (2 * (N / 6)), idxBar21_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxBar21]
      simp [show 3 * (2 * (N / 6)) = N by omega]
    · refine ⟨idxOneBar2 (2 * (N / 6) + 1), idxOneBar2_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxOneBar2]
      have hodd : ¬ Even (2 * (N / 6) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 3 * (2 * (N / 6) + 1) = N by omega]
    · refine ⟨idxOneBar2One (2 * (N / 6) + 1), idxOneBar2One_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxOneBar2One]
      have hodd : ¬ Even (2 * (N / 6) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 3 * (2 * (N / 6) + 1) + 1 = N by omega]
    · refine ⟨idxBar21Bar2 (2 * (N / 6)), idxBar21Bar2_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxBar21Bar2]
      simp [show 3 * (2 * (N / 6)) + 2 = N by omega]
    · refine ⟨idxBar21 (2 * (N / 6) + 1), idxBar21_not_mem_neg_one _, ?_⟩
      rw [eulerWord_idxBar21]
      have hodd : ¬ Even (2 * (N / 6) + 1) := Nat.not_even_iff_odd.mpr (by simp)
      simp [hodd, show 3 * (2 * (N / 6) + 1) = N by omega]
  rcases hex with ⟨s, hns, hweq⟩
  rw [hweq, ← motivicEulerSum_eq_iterInt]
  exact lem_D1 hns

end FamilyEncodings

section PeriodSixCuts

theorem cutLeft_pWord6_of_le {a s₀ N p : ℕ} (hp : p ≤ a) :
    cutLeft .zero (pWord6 a s₀ N) .pos p = .zero := by
  rcases eq_or_ne p 0 with rfl | hpos
  · exact cutLeft_zero _ _ _
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hpos
    have hlt : p - 1 < (pWord6 a s₀ N).length := by rw [length_pWord6]; omega
    rw [← Nat.sub_add_cancel hp1, cutLeft_succ_of_lt hlt, pWord6_getElem_lt (by omega)]

theorem cutLeft_pWord6_add_zero (a s₀ N : ℕ) :
    cutLeft .zero (pWord6 a s₀ N) .pos a = .zero :=
  cutLeft_pWord6_of_le le_rfl

theorem cutLeft_pWord6_add_of_pos {a s₀ N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    cutLeft .zero (pWord6 a s₀ N) .pos (a + m) = periodSixLetter (s₀ + m + 5) := by
  have hlt : a + m - 1 < (pWord6 a s₀ N).length := by rw [length_pWord6]; omega
  rw [show a + m = (a + m - 1) + 1 by omega, cutLeft_succ_of_lt hlt,
    pWord6_getElem_ge (by omega) (by omega),
    ← periodSixLetter_add_six (s₀ + (a + m - 1 - a)),
    show s₀ + (a + m - 1 - a) + 6 = s₀ + m + 5 by omega]

theorem cutLeft_pWord6_add {a s₀ N m : ℕ} (hm : m ≤ N) :
    cutLeft .zero (pWord6 a s₀ N) .pos (a + m) =
      if m = 0 then .zero else periodSixLetter (s₀ + m + 5) := by
  split_ifs with hm0
  · subst hm0; rw [add_zero]; exact cutLeft_pWord6_add_zero a s₀ N
  · exact cutLeft_pWord6_add_of_pos (Nat.pos_of_ne_zero hm0) hm

theorem cutRight_pWord6_add {a s₀ N r m : ℕ} (he : IsValidEnd6 (s₀ + N)) (hm : m + r ≤ N) :
    cutRight .zero (pWord6 a s₀ N) .pos r (a + m) = periodSixLetter (s₀ + m + r) := by
  rcases eq_or_lt_of_le hm with hEq | hLt
  · rw [cutRight_of_add_eq_length (by rw [length_pWord6]; omega),
      show s₀ + m + r = s₀ + N by omega, periodSixLetter_of_isValidEnd6 he]
  · rw [cutRight_of_add_lt_length (by rw [length_pWord6]; omega),
      pWord6_getElem_ge (by omega) (by omega)]
    congr 1
    omega

theorem cutSub_pWord6_add {a s₀ N r m : ℕ} (hm : m + r ≤ N) :
    cutSub (pWord6 a s₀ N) r (a + m) = pWord6 0 (s₀ + m) r := by
  have hlen : (cutSub (pWord6 a s₀ N) r (a + m)).length = r :=
    length_cutSub_of_add_le (r := r) (p := a + m) (by rw [length_pWord6]; omega)
  apply List.ext_getElem (by rw [hlen, length_pWord6, zero_add])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop]
  rw [pWord6_getElem_ge (by omega) (by omega), pWord6_getElem_ge (by omega) (by omega)]
  congr 1
  omega

theorem cutQuot_pWord6_add_step {a s₀ N r m k : ℕ} (hm : m + k + r ≤ N)
    (heq : ∀ j < k, periodSixLetter (s₀ + m + j) = periodSixLetter (s₀ + m + j + r)) :
    cutQuot (pWord6 a s₀ N) r (a + m) = cutQuot (pWord6 a s₀ N) r (a + m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := ih (by omega) (fun j hj ↦ heq j (Nat.lt_succ_of_lt hj))
    rw [hstep, show a + m + (k + 1) = a + m + k + 1 by omega]
    have hp : a + m + k + 1 + r ≤ (pWord6 a s₀ N).length := by rw [length_pWord6]; omega
    have htake : (pWord6 a s₀ N).take (a + m + k + 1) =
        (pWord6 a s₀ N).take (a + m + k) ++ [(pWord6 a s₀ N)[a + m + k]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    have hdrop : (pWord6 a s₀ N).drop (a + m + k + r) =
        (pWord6 a s₀ N)[a + m + k + r]'(by omega) :: (pWord6 a s₀ N).drop (a + m + k + 1 + r) := by
      rw [List.drop_eq_getElem_cons (by omega),
        show a + m + k + r + 1 = a + m + k + 1 + r by omega]
    have hel : (pWord6 a s₀ N)[a + m + k]'(by omega) =
        (pWord6 a s₀ N)[a + m + k + r]'(by omega) := by
      rw [pWord6_getElem_ge (by omega) (by omega), pWord6_getElem_ge (by omega) (by omega),
        show s₀ + (a + m + k - a) = s₀ + m + k by omega,
        show s₀ + (a + m + k + r - a) = s₀ + m + k + r by omega]
      exact heq k (Nat.lt_succ_self k)
    rw [cutQuot_def, cutQuot_def, htake, hdrop, hel, List.append_assoc, List.singleton_append]

theorem cutQuot_pWord6_zero {a s₀ N r : ℕ} (hr : r ≤ N) :
    cutQuot (pWord6 a s₀ N) r a = pWord6 a (s₀ + r) (N - r) := by
  rw [cutQuot_def]
  have hleft : (pWord6 a s₀ N).take a = List.replicate a .zero := by
    apply List.ext_getElem (by simp [length_pWord6])
    intro i hi1 _
    rw [List.getElem_take, pWord6_getElem_lt (by simp [length_pWord6] at hi1; omega),
      List.getElem_replicate]
  have hright : (pWord6 a s₀ N).drop (a + r) = pWord6 0 (s₀ + r) (N - r) := by
    apply List.ext_getElem (by simp [length_pWord6]; omega)
    intro i hi1 _
    rw [List.getElem_drop, pWord6_getElem_ge (by omega) (by simp [length_pWord6] at hi1; omega),
      pWord6_getElem_ge (by omega) (by simp [length_pWord6] at hi1; omega)]
    congr 1
    omega
  rw [hleft, hright, pWord6_def, List.replicate_zero, List.nil_append, pWord6_def]

theorem cutQuot_pWord6_end {a s₀ N r : ℕ} (hr : r ≤ N) :
    cutQuot (pWord6 a s₀ N) r (a + (N - r)) = pWord6 a s₀ (N - r) := by
  rw [cutQuot_def, List.drop_of_length_le (by rw [length_pWord6]; omega), List.append_nil]
  apply List.ext_getElem (by simp [length_pWord6])
  intro i hi1 _
  have hi : i < a + (N - r) := by simp [length_pWord6] at hi1; omega
  rw [List.getElem_take]
  by_cases hia : i < a
  · rw [pWord6_getElem_lt hia, pWord6_getElem_lt hia]
  · rw [pWord6_getElem_ge (Nat.le_of_not_lt hia) (by omega),
      pWord6_getElem_ge (Nat.le_of_not_lt hia) hi]

theorem pWord6_cutSub_reverse {s₀ m m' r : ℕ} (hsum : (2 * s₀ + m + m' + r) % 6 = 2) :
    pWord6 0 (s₀ + m') r = (pWord6 0 (s₀ + m) r).reverse := by
  apply List.ext_getElem (by simp [length_pWord6])
  intro j hj1 _
  have hjr : j < r := by simpa [length_pWord6] using hj1
  rw [List.getElem_reverse, pWord6_getElem_ge (by omega) (by omega),
    pWord6_getElem_ge (by omega) (by rw [length_pWord6]; omega)]
  refine periodSixLetter_eq_of_sum_mod_six ?_
  have hlen : (pWord6 0 (s₀ + m) r).length = r := by rw [length_pWord6, zero_add]
  omega

theorem pWord6_cutSub_negate_reverse {s₀ m m' r : ℕ} (hsum : (2 * s₀ + m + m' + r) % 6 = 5) :
    pWord6 0 (s₀ + m') r = LevelTwoLetter.negateWord (pWord6 0 (s₀ + m) r).reverse := by
  apply List.ext_getElem (by simp [length_pWord6])
  intro j hj1 _
  have hjr : j < r := by simpa [length_pWord6] using hj1
  simp only [LevelTwoLetter.negateWord_def, List.getElem_map, List.getElem_reverse]
  rw [pWord6_getElem_ge (by omega) (by omega),
    pWord6_getElem_ge (by omega) (by rw [length_pWord6]; omega)]
  refine (periodSixLetter_negate_of_sum_mod_six ?_).symm
  have hlen : (pWord6 0 (s₀ + m) r).length = r := by rw [length_pWord6, zero_add]
  omega

theorem pWord6_cutSub_antisymm {s₀ m r : ℕ} (hsum : (2 * (s₀ + m) + r) % 6 = 5) :
    LevelTwoLetter.negateWord (pWord6 0 (s₀ + m) r).reverse = pWord6 0 (s₀ + m) r :=
  (pWord6_cutSub_negate_reverse (s₀ := s₀) (m := m) (m' := m) (by omega)).symm

/-- Any cut starting inside the leading zero prefix (`p < a`) gives a term in `unramifiedTensor`
under the weight-induction hypothesis. -/
theorem pWord6_cutTerm_lt_a_mem {a s₀ N r p : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hr : r < a + N) (hpa : p < a)
    (hp_le : p + r ≤ a + N)
    (ih : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos)) :
    cutTerm r .zero (pWord6 a s₀ N) .pos p ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  set w := pWord6 a s₀ N
  have hlen : w.length = a + N := length_pWord6 a s₀ N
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
      exact pWord6_getElem_lt (by omega)
    rw [cutTerm_eq_zero_of_all_zero hodd (by rw [hlen]; exact hp_le) hz]
    exact Submodule.zero_mem _
  · have ha_lt : a < p + r := Nat.lt_of_not_ge hle_a
    rcases eq_or_lt_of_le hp_le with hEq | hLt
    · have hquot_zero : motivicIterInt .zero (cutQuot w r p) .pos = 0 := by
        rw [cutQuot_def, List.drop_of_length_le (by rw [hlen]; omega), List.append_nil]
        have htake : w.take p = List.replicate p .zero := by
          apply List.ext_getElem (by simp [hlen]; omega)
          intro i hi1 _
          rw [List.getElem_take, pWord6_getElem_lt (by simp [hlen] at hi1; omega),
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
      have hr_right : cutRight .zero w .pos r p = periodSixLetter (s₀ + k) := by
        rw [cutRight_of_add_lt_length (by rw [hlen]; exact hLt),
          pWord6_getElem_ge (by omega) hLt]
      by_cases hz : periodSixLetter (s₀ + k) = .zero
      · have hlr : cutLeft .zero w .pos p = cutRight .zero w .pos r p :=
          (cutLeft_pWord6_of_le hpa.le).trans (hr_right.trans hz).symm
        rw [cutTerm_eq_zero_of_same_end hr_pos (by rw [hlen]; exact hp_le) hlr]
        exact Submodule.zero_mem _
      · have hsub_eq : cutSub w r p = pWord6 j s₀ k := by
          have hls : (cutSub w r p).length = r :=
            length_cutSub_of_add_le (r := r) (p := p) (by rw [hlen]; exact hp_le)
          apply List.ext_getElem (by rw [hls, length_pWord6]; omega)
          intro i hi1 _
          have hir : i < r := hls ▸ hi1
          simp only [cutSub_def, List.getElem_take, List.getElem_drop]
          by_cases hij : i < j
          · rw [pWord6_getElem_lt (by omega), pWord6_getElem_lt hij]
          · rw [pWord6_getElem_ge (by omega) (by omega), pWord6_getElem_ge (by omega) (by omega)]
            congr 1
            omega
        have hquot_eq : cutQuot w r p = pWord6 (a - j) ((s₀ + k) % 6) (N - k) := by
          rw [cutQuot_def, pWord6_mod_six]
          have htake_len : (w.take p).length = p := by simp [hlen]; omega
          apply List.ext_getElem (by simp [hlen, length_pWord6]; omega)
          intro i hi1 _
          have hi : i < a + N - r := by simp [hlen] at hi1; omega
          by_cases hip : i < p
          · rw [List.getElem_append_left (by rw [htake_len]; exact hip), List.getElem_take,
              pWord6_getElem_lt (by omega), pWord6_getElem_lt (by omega)]
          · rw [List.getElem_append_right (by rw [htake_len]; exact Nat.le_of_not_lt hip),
              List.getElem_drop]
            have hidx_lt : p + r + (i - p) < a + N := by omega
            have hge_aj : a - j ≤ i := by omega
            have hlt_ajN : i < a - j + (N - k) := by omega
            have hw_idx : w[p + r + (i - (w.take p).length)]'(by
                rw [hlen]; omega) = w[p + r + (i - p)]'(by rw [hlen]; exact hidx_lt) := by
              congr 1; omega
            rw [hw_idx, pWord6_getElem_ge (by omega) hidx_lt, pWord6_getElem_ge hge_aj hlt_ajN]
            congr 1
            omega
        have hs' : IsValidStart6 ((s₀ + k) % 6) := isValidStart6_mod_six hz
        have he' : IsValidEnd6 ((s₀ + k) % 6 + (N - k)) := by
          rw [isValidEnd6_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show s₀ + k + (N - k) = s₀ + N by omega]
          exact he
        have ihR := ih (a - j) ((s₀ + k) % 6) (N - k) hs' he' (by omega)
        have ihL : IsUnramified r
            (motivicIterInt .zero (pWord6 j s₀ k) (periodSixLetter (s₀ + k))) := by
          rcases (periodSixLetter_ne_zero_iff (s₀ + k)).mp hz with hk0 | hk0 | hk0 | hk0
          · have hpos : periodSixLetter (s₀ + k) = .pos := by simp [periodSixLetter_def, hk0]
            rw [hpos, show r = j + k by omega]
            exact ih j s₀ k hs₀ (Or.inl hk0) (by omega)
          · have hpos : periodSixLetter (s₀ + k) = .pos := by simp [periodSixLetter_def, hk0]
            rw [hpos, show r = j + k by omega]
            exact ih j s₀ k hs₀ (Or.inr hk0) (by omega)
          · have hneg : periodSixLetter (s₀ + k) = .neg := by simp [periodSixLetter_def, hk0]
            rw [hneg, motivicIterInt_zero_neg, pWord6_negateWord, ← pWord6_mod_six,
              show r = j + k by omega]
            exact ih j ((s₀ + 3) % 6) k (isValidStart6_add_three_mod_six hs₀)
              (by
                rw [isValidEnd6_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show s₀ + 3 + k = s₀ + k + 3 by omega]
                exact isValidEnd6_add_three (Or.inl hk0))
              (by omega)
          · have hneg : periodSixLetter (s₀ + k) = .neg := by simp [periodSixLetter_def, hk0]
            rw [hneg, motivicIterInt_zero_neg, pWord6_negateWord, ← pWord6_mod_six,
              show r = j + k by omega]
            exact ih j ((s₀ + 3) % 6) k (isValidStart6_add_three_mod_six hs₀)
              (by
                rw [isValidEnd6_iff, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                  show s₀ + 3 + k = s₀ + k + 3 by omega]
                exact isValidEnd6_add_three (Or.inr hk0))
              (by omega)
        rw [cutTerm_def, cutLeft_pWord6_of_le hpa.le, hr_right, hsub_eq, hquot_eq,
          show a + N - r = (a - j) + (N - k) by omega]
        exact tmul_mem_unramifiedTensor_of_isUnramified ihL ihR

/-- Helper to split a derivation cut sum on `pWord6` into `p < a` and `m < N + 1 - r`. -/
theorem pWord6_deriv_sum_split {a s₀ N r : ℕ} (hs₀ : IsValidStart6 s₀)
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hr : r < a + N)
    (ih : ∀ a' s₀' N', IsValidStart6 s₀' → IsValidEnd6 (s₀' + N') → a' + N' < a + N →
      IsUnramified (a' + N') (motivicIterInt .zero (pWord6 a' s₀' N') .pos))
    (hge : r ≤ N →
      ∑ m ∈ Finset.range (N + 1 - r), cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) ∈
        motivicEulerSumRing.unramifiedTensor r (a + N - r)) :
    motivicDeriv r (motivicIterInt .zero (pWord6 a s₀ N) .pos) ∈
      motivicEulerSumRing.unramifiedTensor r (a + N - r) := by
  rw [motivicDeriv_iterInt_eq_sum hodd, length_pWord6]
  by_cases hrN : r ≤ N
  · rw [show a + N + 1 - r = a + (N + 1 - r) by omega, Finset.sum_range_add]
    refine Submodule.add_mem _ ?_ (hge hrN)
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hpa : p < a := Finset.mem_range.mp hp
    exact pWord6_cutTerm_lt_a_mem hs₀ he hodd hr hpa (by omega) ih
  · refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hlt : p < a + N + 1 - r := Finset.mem_range.mp hp
    have hpa : p < a := by omega
    exact pWord6_cutTerm_lt_a_mem hs₀ he hodd hr hpa (by omega) ih

theorem pWord6_cutTerm_add_eq_zero_of_reverse {a s₀ N r m : ℕ}
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hm : m + 1 + r ≤ N)
    (hquot : periodSixLetter (s₀ + m) = periodSixLetter (s₀ + m + r))
    (hl : cutLeft .zero (pWord6 a s₀ N) .pos (a + (m + 1)) =
      periodSixLetter ((s₀ + m + r) % 6))
    (hr' : periodSixLetter ((s₀ + m + 1 + r) % 6) =
      cutLeft .zero (pWord6 a s₀ N) .pos (a + m))
    (hsub : (2 * s₀ + m + (m + 1) + r) % 6 = 2) :
    cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord6 a s₀ N) .pos (a + (m + 1)) = 0 := by
  refine cutTerm_add_eq_zero_of_reverse hodd (by rw [length_pWord6]; omega) ?_ ?_ ?_ ?_
  · rw [show a + (m + 1) = a + m + 1 by omega]
    exact cutQuot_pWord6_add_step hm fun j hj ↦ by rw [Nat.lt_one_iff.mp hj, add_zero]; exact hquot
  · rw [hl, cutRight_pWord6_add he (by omega), periodSixLetter_mod_six]
  · rw [cutRight_pWord6_add he hm, ← periodSixLetter_mod_six (s₀ + (m + 1) + r),
      show s₀ + (m + 1) + r = s₀ + m + 1 + r by omega, hr']
  · rw [cutSub_pWord6_add hm, cutSub_pWord6_add (m := m) (by omega)]
    exact pWord6_cutSub_reverse hsub

theorem pWord6_cutTerm_rev_back {a s₀ N r m : ℕ}
    (he : IsValidEnd6 (s₀ + N)) (hodd : Odd r) (hm1 : 1 ≤ m) (hm : m + r ≤ N)
    (hquot : periodSixLetter (s₀ + (m - 1)) = periodSixLetter (s₀ + (m - 1) + r))
    (hl : cutLeft .zero (pWord6 a s₀ N) .pos (a + m) =
      periodSixLetter ((s₀ + (m - 1) + r) % 6))
    (hr' : periodSixLetter ((s₀ + m + r) % 6) =
      cutLeft .zero (pWord6 a s₀ N) .pos (a + (m - 1)))
    (hsub : (2 * s₀ + (m - 1) + m + r) % 6 = 2) :
    cutTerm r .zero (pWord6 a s₀ N) .pos (a + m) +
      cutTerm r .zero (pWord6 a s₀ N) .pos (a + (m - 1)) = 0 := by
  rw [add_comm]
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
  have h := pWord6_cutTerm_add_eq_zero_of_reverse (a := a) (s₀ := s₀) (N := N) (r := r)
    (m := m - 1) he hodd (by omega) hquot
    (by rw [hm_eq]; exact hl)
    (by rw [show s₀ + (m - 1) + 1 + r = s₀ + m + r by omega]; exact hr')
    (by rw [hm_eq]; exact hsub)
  simpa [hm_eq] using h

end PeriodSixCuts

end Papers.arxiv_2309_06925
