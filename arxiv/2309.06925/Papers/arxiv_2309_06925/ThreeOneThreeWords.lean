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

public import Papers.arxiv_2309_06925.ThreeOneThreePeriod
public import Papers.arxiv_2309_06925.ZhaoLift

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


/-!
# Section 6 Words and Shuffle Identity for $\{3\}_a, 1, \{3\}_b$ (`arXiv:2309.06925v1`)

This module defines the word encodings, motivic sums, and shuffle identity needed for Section 6 of
Ce Xu and Jianqiang Zhao, *On some unramified families of motivic Euler sums*
(`arXiv:2309.06925v1`).

## Main declarations

- `Papers.arxiv_2309_06925.threeFourThreeList`,
  `Papers.arxiv_2309_06925.threeOneThreeList`,
  `Papers.arxiv_2309_06925.sumMotivicThreeFourThree`,
  `Papers.arxiv_2309_06925.sumMotivicThreeOneThree`: compositions and motivic sums for
  $(3_\alpha, 4, 3_{m - 1 - \alpha})$ and $(3_a, 1, 3_b)$.
- `Papers.arxiv_2309_06925.word3`, `Papers.arxiv_2309_06925.word343`,
  `Papers.arxiv_2309_06925.word313`: level-two words and cut-slice helpers.
- `Papers.arxiv_2309_06925.motivicMZV_one_three_eq_neg_three_sum`:
  $\zeta_1^{\mathfrak{m}}(3_m) = -3 \sum_{\alpha = 0}^{m - 1} \zeta^{\mathfrak{m}}(3_\alpha, 4,
  3_{m - 1 - \alpha})$.

## Source correspondence

Corresponds to Section 6 (`\label{equ:12bar1MotivicN}`, `\label{equ:type(i)Contr313}`) of
`main.tex` (`arXiv:2309.06925v1`):
- Equations `(6.1)` (`\label{equ:12bar1MotivicN}`) and `(6.6)` (`\label{equ:type(i)Contr313}`):
  `sumMotivicThreeOneThree`, `sumMotivicThreeFourThree`, `motivicMZV_one_three_eq_neg_three_sum`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_06925

open Finset MultipleZeta PaperLib.MultipleZeta TensorProduct

section ThreeOneThreeWords

/-- Composition $(3_\alpha, 4, 3_{m - 1 - \alpha})$. -/
def threeFourThreeList (m α : ℕ) : List ℕ :=
  List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3

/-- Composition $(3_a, 1, 3_{m - a})$. -/
def threeOneThreeList (m a : ℕ) : List ℕ :=
  List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3

theorem threeFourThreeList_def (m α : ℕ) :
    threeFourThreeList m α = List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3 := rfl

theorem threeOneThreeList_def (m a : ℕ) :
    threeOneThreeList m a = List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3 := rfl

theorem pos_replicate_three (m : ℕ) : ∀ c ∈ List.replicate m 3, 1 ≤ c := by
  intro c hc
  rcases List.mem_replicate.mp hc with ⟨_, rfl⟩
  decide

theorem pos_threeFourThreeList (m α : ℕ) : ∀ c ∈ threeFourThreeList m α, 1 ≤ c := by
  intro c hc
  simp only [threeFourThreeList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

theorem pos_threeOneThreeList (m a : ℕ) : ∀ c ∈ threeOneThreeList m a, 1 ≤ c := by
  intro c hc
  simp only [threeOneThreeList_def, List.mem_append, List.mem_replicate, List.mem_singleton] at hc
  rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega

/-- Motivic sum $\sum_{\alpha=0}^{m-1} \zeta^{\mathfrak{m}}(3_\alpha, 4, 3_{m-1-\alpha})$. -/
noncomputable def sumMotivicThreeFourThree (m : ℕ) : MotivicEulerSum :=
  ∑ α ∈ Finset.range m,
    motivicMZV 0 (threeFourThreeList m α) (pos_threeFourThreeList m α)

/-- Motivic sum $\sum_{a+b=m,\, 2 \nmid b} \zeta^{\mathfrak{m}}(3_a, 1, 3_b)$. -/
noncomputable def sumMotivicThreeOneThree (m : ℕ) : MotivicEulerSum :=
  ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
    motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a)

theorem sumMotivicThreeFourThree_def (m : ℕ) :
    sumMotivicThreeFourThree m =
      ∑ α ∈ Finset.range m,
        motivicMZV 0 (threeFourThreeList m α) (pos_threeFourThreeList m α) := rfl

theorem sumMotivicThreeOneThree_def (m : ℕ) :
    sumMotivicThreeOneThree m =
      ∑ a ∈ (Finset.range (m + 1)).filter (fun a ↦ ¬ 2 ∣ (m - a)),
        motivicMZV 0 (threeOneThreeList m a) (pos_threeOneThreeList m a) := rfl

theorem ofPosList_append (l₁ l₂ : List ℕ) (h₁ : ∀ c ∈ l₁, 1 ≤ c)
    (h₂ : ∀ c ∈ l₂, 1 ≤ c) :
    SignedIndex.ofPosList (l₁ ++ l₂) (fun c hc ↦ by
        rcases List.mem_append.mp hc with hc1 | hc2
        · exact h₁ c hc1
        · exact h₂ c hc2) =
      SignedIndex.ofPosList l₁ h₁ ++ SignedIndex.ofPosList l₂ h₂ := by
  induction l₁ with
  | nil => simp [SignedIndex.ofPosList_nil]
  | cons a t ih =>
    simp only [List.cons_append, SignedIndex.ofPosList_cons]
    congr 1
    exact ih (fun c hc ↦ h₁ c (List.mem_cons_of_mem a hc))

theorem eulerSignProd_ofPosList (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) :
    eulerSignProd (SignedIndex.ofPosList l hl) = true := by
  induction l with
  | nil => simp [SignedIndex.ofPosList_nil]
  | cons x xs ih =>
    simp only [SignedIndex.ofPosList_cons, eulerSignProd_cons]
    rw [ih (fun c hc ↦ hl c (List.mem_cons_of_mem x hc))]
    rfl

theorem weight_ofPosList_replicate_three (m : ℕ) :
    SignedIndex.weight (SignedIndex.ofPosList (List.replicate m 3) (pos_replicate_three m)) =
      3 * m := by
  induction m with
  | zero => simp [SignedIndex.ofPosList_nil]
  | succ m ih =>
    simp only [List.replicate_succ, SignedIndex.ofPosList_cons, SignedIndex.weight_cons,
      SignedIndex.ofPos_abs]
    rw [ih]
    ring

theorem weight_ofPosList_threeFourThree {m α : ℕ} (hα : α < m) :
    SignedIndex.weight (SignedIndex.ofPosList (threeFourThreeList m α)
      (pos_threeFourThreeList m α)) = 3 * m + 1 := by
  have h4 : ∀ c ∈ ([4] : List ℕ), 1 ≤ c := by decide
  have hpre : ∀ c ∈ List.replicate α 3 ++ [4], 1 ≤ c := fun c hc ↦
    pos_threeFourThreeList m α c (List.mem_append_left _ hc)
  have hsplit : SignedIndex.ofPosList (threeFourThreeList m α) (pos_threeFourThreeList m α) =
      SignedIndex.ofPosList (List.replicate α 3) (pos_replicate_three α) ++
        SignedIndex.ofPosList [4] h4 ++
        SignedIndex.ofPosList (List.replicate (m - 1 - α) 3)
          (pos_replicate_three (m - 1 - α)) := by
    change SignedIndex.ofPosList (List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate α 3) [4] (pos_replicate_three α) h4]
  rw [hsplit, SignedIndex.weight_append, SignedIndex.weight_append,
    weight_ofPosList_replicate_three, weight_ofPosList_replicate_three]
  have hw4 : SignedIndex.weight (SignedIndex.ofPosList [4] h4) = 4 := by
    simp only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil, SignedIndex.weight_cons,
      SignedIndex.weight_nil, SignedIndex.ofPos_abs]
  rw [hw4]
  omega

theorem weight_ofPosList_threeOneThree {m a : ℕ} (ha : a ≤ m) :
    SignedIndex.weight (SignedIndex.ofPosList (threeOneThreeList m a)
      (pos_threeOneThreeList m a)) = 3 * m + 1 := by
  have h1 : ∀ c ∈ ([1] : List ℕ), 1 ≤ c := by decide
  have hpre : ∀ c ∈ List.replicate a 3 ++ [1], 1 ≤ c := fun c hc ↦
    pos_threeOneThreeList m a c (List.mem_append_left _ hc)
  have hsplit : SignedIndex.ofPosList (threeOneThreeList m a) (pos_threeOneThreeList m a) =
      SignedIndex.ofPosList (List.replicate a 3) (pos_replicate_three a) ++
        SignedIndex.ofPosList [1] h1 ++
        SignedIndex.ofPosList (List.replicate (m - a) 3) (pos_replicate_three (m - a)) := by
    change SignedIndex.ofPosList (List.replicate a 3 ++ [1] ++ List.replicate (m - a) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate a 3) [1] (pos_replicate_three a) h1]
  rw [hsplit, SignedIndex.weight_append, SignedIndex.weight_append,
    weight_ofPosList_replicate_three, weight_ofPosList_replicate_three]
  have hw1 : SignedIndex.weight (SignedIndex.ofPosList [1] h1) = 1 := by
    simp only [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil, SignedIndex.weight_cons,
      SignedIndex.weight_nil, SignedIndex.ofPos_abs]
  rw [hw1]
  omega

theorem sumMotivicThreeFourThree_mem_weightPiece (m : ℕ) :
    sumMotivicThreeFourThree m ∈ motivicWeightPiece (3 * m + 1) := by
  refine Submodule.sum_mem _ fun α hα ↦ ?_
  rw [motivicMZV_eq_eulerSum]
  have h := motivicEulerSum_mem_weightPiece 0
    (SignedIndex.ofPosList (threeFourThreeList m α) (pos_threeFourThreeList m α))
  rwa [zero_add, weight_ofPosList_threeFourThree (Finset.mem_range.mp hα)] at h

theorem sumMotivicThreeOneThree_mem_weightPiece (m : ℕ) :
    sumMotivicThreeOneThree m ∈ motivicWeightPiece (3 * m + 1) := by
  refine Submodule.sum_mem _ fun a ha ↦ ?_
  rw [motivicMZV_eq_eulerSum]
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  have h := motivicEulerSum_mem_weightPiece 0
    (SignedIndex.ofPosList (threeOneThreeList m a) (pos_threeOneThreeList m a))
  rwa [zero_add, weight_ofPosList_threeOneThree ha'] at h

theorem not_mem_neg_one_ofPosList (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) :
    SignedIndex.neg 1 ∉ SignedIndex.ofPosList l hl := by
  induction l with
  | nil => simp [SignedIndex.ofPosList_nil]
  | cons x xs ih =>
    simp only [SignedIndex.ofPosList_cons, List.mem_cons]
    rintro (h | h)
    · have hsgn : (SignedIndex.neg 1).sgn = (SignedIndex.ofPos (hl x List.mem_cons_self)).sgn :=
        congrArg SignedIndex.sgn h
      rw [SignedIndex.neg_sgn, SignedIndex.ofPos_sgn] at hsgn
      norm_num at hsgn
    · exact ih (fun c hc ↦ hl c (List.mem_cons_of_mem x hc)) h

/-- Level-two word $(1, 0, 0)_m$ representing $\zeta(3_m)$. -/
def word3 (m : ℕ) : List LevelTwoLetter :=
  List.flatten (List.replicate m [.pos, .zero, .zero])

/-- Level-two word representing $\zeta(3_a, 4, 3_b)$. -/
def word343 (a b : ℕ) : List LevelTwoLetter :=
  word3 a ++ [.pos, .zero, .zero, .zero] ++ word3 b

/-- Level-two word representing $\zeta(3_a, 1, 3_b)$. -/
def word313 (a b : ℕ) : List LevelTwoLetter :=
  word3 a ++ [.pos] ++ word3 b

theorem word3_def (m : ℕ) : word3 m = List.flatten (List.replicate m [.pos, .zero, .zero]) := rfl
theorem word343_def (a b : ℕ) : word343 a b = word3 a ++ [.pos, .zero, .zero, .zero] ++ word3 b :=
  rfl
theorem word313_def (a b : ℕ) : word313 a b = word3 a ++ [.pos] ++ word3 b := rfl

theorem word3_zero : word3 0 = [] := rfl

theorem word3_succ (m : ℕ) : word3 (m + 1) = [.pos, .zero, .zero] ++ word3 m := by
  simp [word3_def, List.replicate_succ]

theorem word3_add (a b : ℕ) : word3 (a + b) = word3 a ++ word3 b := by
  rw [word3_def, word3_def, word3_def, List.replicate_add, List.flatten_append]

theorem length_word3 (m : ℕ) : (word3 m).length = 3 * m := by
  induction m with
  | zero => simp [word3_zero]
  | succ m ih => rw [word3_succ, List.length_append, ih]; simp; ring

theorem length_word313 (a b : ℕ) : (word313 a b).length = 3 * a + 1 + 3 * b := by
  simp [word313_def, length_word3]; ring

theorem length_word343 (a b : ℕ) : (word343 a b).length = 3 * a + 4 + 3 * b := by
  simp [word343_def, length_word3]; ring

theorem word3_getElem {m i : ℕ} (hi : i < 3 * m) :
    (word3 m)[i]'(by rw [length_word3]; exact hi) = if i % 3 = 0 then .pos else .zero := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have hcons := word3_succ m
    have hget : (word3 (m + 1))[i]'(by rw [length_word3]; exact hi) =
        ([LevelTwoLetter.pos, .zero, .zero] ++ word3 m)[i]'(by
          rw [← hcons, length_word3]; exact hi) := by
      congr 1
    rw [hget]
    by_cases hi3 : i < 3
    · rw [List.getElem_append_left (by simpa using hi3)]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> rfl
    · have hge : 3 ≤ i := Nat.le_of_not_lt hi3
      rw [List.getElem_append_right (by simpa using hge)]
      have hidx : (word3 m)[i - ([LevelTwoLetter.pos, .zero, .zero] :
          List LevelTwoLetter).length]'(by rw [length_word3]; simp; omega) =
          (word3 m)[i - 3]'(by rw [length_word3]; omega) := by
        congr 1
      rw [hidx, ih (by omega), show (i - 3) % 3 = i % 3 by omega]

theorem eulerWord_replicate_three (a m : ℕ) :
    eulerWord a (SignedIndex.ofPosList (List.replicate m 3) (pos_replicate_three m)) =
      List.replicate a .zero ++ word3 m := by
  rw [eulerWord_eq_replicate_append]
  congr 1
  induction m with
  | zero => simp [SignedIndex.ofPosList_nil, word3_zero]
  | succ m ih =>
    have h1 : ∀ c ∈ ([3] : List ℕ), 1 ≤ c := by decide
    have hcat : SignedIndex.ofPosList (List.replicate (m + 1) 3) (pos_replicate_three (m + 1)) =
        SignedIndex.ofPosList [3] h1 ++
          SignedIndex.ofPosList (List.replicate m 3) (pos_replicate_three m) := by
      simp [List.replicate_succ, SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil]
    rw [hcat, eulerWord_append, eulerSignProd_ofPosList]
    simp only [↓reduceIte]
    rw [ih, word3_succ]
    congr 1

theorem eulerWord_threeFourThree (m α : ℕ) :
    eulerWord 0 (SignedIndex.ofPosList (threeFourThreeList m α) (pos_threeFourThreeList m α)) =
      word343 α (m - 1 - α) := by
  have h4 : ∀ c ∈ ([4] : List ℕ), 1 ≤ c := by decide
  have hpre : ∀ c ∈ List.replicate α 3 ++ [4], 1 ≤ c := fun c hc ↦
    pos_threeFourThreeList m α c (List.mem_append_left _ hc)
  have hsplit : SignedIndex.ofPosList (threeFourThreeList m α) (pos_threeFourThreeList m α) =
      SignedIndex.ofPosList (List.replicate α 3) (pos_replicate_three α) ++
        SignedIndex.ofPosList [4] h4 ++
        SignedIndex.ofPosList (List.replicate (m - 1 - α) 3)
          (pos_replicate_three (m - 1 - α)) := by
    change SignedIndex.ofPosList (List.replicate α 3 ++ [4] ++ List.replicate (m - 1 - α) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate α 3) [4] (pos_replicate_three α) h4]
  rw [hsplit, eulerWord_append, eulerWord_append, eulerSignProd_ofPosList,
    eulerSignProd_ofPosList]
  simp only [↓reduceIte]
  have hw_a : eulerWord 0 (SignedIndex.ofPosList (List.replicate α 3)
      (pos_replicate_three α)) = word3 α := by
    simpa using eulerWord_replicate_three 0 α
  have hw_b : eulerWord 0 (SignedIndex.ofPosList (List.replicate (m - 1 - α) 3)
      (pos_replicate_three (m - 1 - α))) = word3 (m - 1 - α) := by
    simpa using eulerWord_replicate_three 0 (m - 1 - α)
  have hw4 : eulerWord 0 (SignedIndex.ofPosList [4] h4) = [.pos, .zero, .zero, .zero] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      ← zetaWord_eq_eulerWord (by omega), zetaWord_of_pos (by omega)]
    rfl
  rw [hw_a, hw4, hw_b, word343_def]

theorem eulerWord_threeOneThree (a b : ℕ) :
    eulerWord 0 (SignedIndex.ofPosList (threeOneThreeList (a + b) a)
      (pos_threeOneThreeList (a + b) a)) = word313 a b := by
  have h1 : ∀ c ∈ ([1] : List ℕ), 1 ≤ c := by decide
  have hsub : a + b - a = b := Nat.add_sub_cancel_left a b
  have hpre : ∀ c ∈ List.replicate a 3 ++ [1], 1 ≤ c := fun c hc ↦
    pos_threeOneThreeList (a + b) a c (List.mem_append_left _ hc)
  have hsplit : SignedIndex.ofPosList (threeOneThreeList (a + b) a)
        (pos_threeOneThreeList (a + b) a) =
      SignedIndex.ofPosList (List.replicate a 3) (pos_replicate_three a) ++
        SignedIndex.ofPosList [1] h1 ++
        SignedIndex.ofPosList (List.replicate (a + b - a) 3)
          (pos_replicate_three (a + b - a)) := by
    change SignedIndex.ofPosList
      (List.replicate a 3 ++ [1] ++ List.replicate (a + b - a) 3) _ = _
    rw [ofPosList_append _ _ hpre (pos_replicate_three _),
      ofPosList_append (List.replicate a 3) [1] (pos_replicate_three a) h1]
  rw [hsplit, eulerWord_append, eulerWord_append, eulerSignProd_ofPosList,
    eulerSignProd_ofPosList]
  simp only [↓reduceIte]
  have hw_a : eulerWord 0 (SignedIndex.ofPosList (List.replicate a 3)
      (pos_replicate_three a)) = word3 a := by
    simpa using eulerWord_replicate_three 0 a
  have hw_b : eulerWord 0 (SignedIndex.ofPosList (List.replicate (a + b - a) 3)
      (pos_replicate_three (a + b - a))) = word3 b := by
    rw [hsub]
    simpa using eulerWord_replicate_three 0 b
  have hw1 : eulerWord 0 (SignedIndex.ofPosList [1] h1) = [.pos] := by
    rw [SignedIndex.ofPosList_cons, SignedIndex.ofPosList_nil,
      ← zetaWord_eq_eulerWord (by omega), zetaWord_of_pos le_rfl]
    rfl
  rw [hw_a, hw1, hw_b, word313_def]

theorem word313_getElem_lt {a b i : ℕ} (hi : i < 3 * a) :
    (word313 a b)[i]'(by rw [length_word313]; omega) =
      if i % 3 = 0 then .pos else .zero := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos]).length = 3 * a + 1 := by
    simp [length_word3]
  simp only [word313_def]
  rw [List.getElem_append_left (by rw [hlen]; omega),
    List.getElem_append_left (by rw [length_word3]; exact hi)]
  exact word3_getElem hi

theorem word313_getElem_mid (a b : ℕ) :
    (word313 a b)[3 * a]'(by rw [length_word313]; omega) = .pos := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos]).length = 3 * a + 1 := by
    simp [length_word3]
  simp only [word313_def]
  rw [List.getElem_append_left (by rw [hlen]; omega),
    List.getElem_append_right (by rw [length_word3])]
  simp [length_word3]

theorem word313_getElem_gt {a b i : ℕ} (hi1 : 3 * a + 1 ≤ i) (hi2 : i < 3 * a + 1 + 3 * b) :
    (word313 a b)[i]'(by rw [length_word313]; exact hi2) =
      if i % 3 = 1 then .pos else .zero := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos]).length = 3 * a + 1 := by
    simp [length_word3]
  simp only [word313_def]
  rw [List.getElem_append_right (by rw [hlen]; exact hi1)]
  have hidx : (word3 b)[i - (word3 a ++ [LevelTwoLetter.pos]).length]'(by
      rw [hlen, length_word3]; omega) =
      (word3 b)[i - (3 * a + 1)]'(by rw [length_word3]; omega) := by
    congr 1; rw [hlen]
  rw [hidx, word3_getElem (by omega)]
  simp only [show ((i - (3 * a + 1)) % 3 = 0) ↔ (i % 3 = 1) by omega]

theorem cutLeft_word313_le {a b p : ℕ} (hp : p ≤ 3 * a) :
    cutLeft .zero (word313 a b) .pos p =
      if p ≠ 0 ∧ p % 3 = 1 then .pos else .zero := by
  rcases eq_or_ne p 0 with rfl | hpos
  · simp [cutLeft_zero]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hpos
    have hlt : p - 1 < (word313 a b).length := by rw [length_word313]; omega
    conv_lhs => rw [← Nat.sub_add_cancel hp1]
    rw [cutLeft_succ_of_lt hlt, word313_getElem_lt (by omega)]
    simp [hpos, show ((p - 1) % 3 = 0) ↔ (p % 3 = 1) by omega]

theorem cutLeft_word313_mid (a b : ℕ) :
    cutLeft .zero (word313 a b) .pos (3 * a + 1) = .pos := by
  have hlt : 3 * a < (word313 a b).length := by rw [length_word313]; omega
  rw [cutLeft_succ_of_lt hlt, word313_getElem_mid]

theorem cutLeft_word313_gt {a b p : ℕ} (hp1 : 3 * a + 2 ≤ p)
    (hp2 : p ≤ 3 * a + 1 + 3 * b) :
    cutLeft .zero (word313 a b) .pos p = if p % 3 = 2 then .pos else .zero := by
  have hlt : p - 1 < (word313 a b).length := by rw [length_word313]; omega
  conv_lhs => rw [show p = (p - 1) + 1 by omega]
  rw [cutLeft_succ_of_lt hlt, word313_getElem_gt (by omega) (by omega)]
  simp only [show ((p - 1) % 3 = 1) ↔ (p % 3 = 2) by omega]

theorem cutRight_word313_le {a b r p : ℕ} (hp : p + r ≤ 3 * a) :
    cutRight .zero (word313 a b) .pos r p =
      if (p + r) % 3 = 0 then .pos else .zero := by
  have hlt : p + r < (word313 a b).length := by rw [length_word313]; omega
  rw [cutRight_of_add_lt_length hlt]
  rcases eq_or_lt_of_le hp with hEq | hLt
  · have hget : (word313 a b)[p + r]'hlt =
        (word313 a b)[3 * a]'(by rw [length_word313]; omega) := by congr 1
    rw [hget, word313_getElem_mid, show (p + r) % 3 = 0 by omega]
    simp
  · exact word313_getElem_lt hLt

theorem cutRight_word313_gt {a b r p : ℕ} (hp1 : 3 * a + 1 ≤ p + r)
    (hp2 : p + r ≤ 3 * a + 1 + 3 * b) :
    cutRight .zero (word313 a b) .pos r p =
      if (p + r) % 3 = 1 then .pos else .zero := by
  have hlen : (word313 a b).length = 3 * a + 1 + 3 * b := length_word313 a b
  rcases eq_or_lt_of_le hp2 with hEq | hLt
  · rw [cutRight_of_add_eq_length (hEq.trans hlen.symm), hEq,
      show (3 * a + 1 + 3 * b) % 3 = 1 by omega]
    simp
  · rw [cutRight_of_add_lt_length (hlen ▸ hLt), word313_getElem_gt hp1 hLt]

theorem cutSub_word3_slice {a b r p : ℕ} (hp : p + r ≤ 3 * a) :
    cutSub (word313 a b) r p =
      List.ofFn fun j : Fin r ↦ if (p + j) % 3 = 0 then LevelTwoLetter.pos else .zero := by
  have hlen := length_cutSub_of_add_le (w := word313 a b) (r := r) (p := p)
    (by rw [length_word313]; omega)
  apply List.ext_getElem (by rw [hlen, List.length_ofFn])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact word313_getElem_lt (by omega)

theorem cutSub_word3_tail_slice {a b r p : ℕ} (hp1 : 3 * a + 1 ≤ p)
    (hp2 : p + r ≤ 3 * a + 1 + 3 * b) :
    cutSub (word313 a b) r p =
      List.ofFn fun j : Fin r ↦ if (p + j) % 3 = 1 then LevelTwoLetter.pos else .zero := by
  have hlen := length_cutSub_of_add_le (w := word313 a b) (r := r) (p := p)
    (by rw [length_word313]; omega)
  apply List.ext_getElem (by rw [hlen, List.length_ofFn])
  intro j hj1 _
  have hjr : j < r := hlen ▸ hj1
  simp only [cutSub_def, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  exact word313_getElem_gt (by omega) (by omega)

theorem cutQuot_word313_pre {a b r p : ℕ} (hpa : p + r ≤ 3 * a) :
    cutQuot (word313 a b) r p =
      cutQuot (word3 a) r p ++ [.pos] ++ word3 b := by
  rw [cutQuot_def, cutQuot_def, word313_def, List.append_assoc,
    List.take_append_of_le_length (by rw [length_word3]; omega),
    List.drop_append_of_le_length (by rw [length_word3]; omega)]
  simp only [List.append_assoc]

theorem cutQuot_word313_post {a b r p : ℕ} (hp1 : 3 * a + 1 ≤ p) :
    cutQuot (word313 a b) r p =
      word3 a ++ [.pos] ++ cutQuot (word3 b) r (p - (3 * a + 1)) := by
  have hlen : (word3 a ++ [LevelTwoLetter.pos]).length = 3 * a + 1 := by simp [length_word3]
  rw [cutQuot_def, cutQuot_def, word313_def,
    List.take_append, List.take_of_length_le (by rw [hlen]; omega),
    List.drop_append, List.drop_of_length_le (by rw [hlen]; omega),
    hlen, List.nil_append, show p + r - (3 * a + 1) = p - (3 * a + 1) + r by omega,
    List.append_assoc]

theorem cutQuot_eq_of_eq_prefix_suffix {w : List LevelTwoLetter} {r p q : ℕ}
    (hpq : p ≤ q) (hqr : q + r ≤ w.length)
    (hshift : (w.drop (p + r)).take (q - p) = (w.drop p).take (q - p)) :
    cutQuot w r p = cutQuot w r q := by
  have htake_q : w.take q = w.take p ++ (w.drop p).take (q - p) := by
    conv_lhs => rw [← List.take_append_drop p w, List.take_append]
    congr 1
    · rw [List.take_take, Nat.min_eq_right hpq]
    · simp only [List.length_take]
      rw [Nat.min_eq_left (by omega : p ≤ w.length)]
  have hdrop_p : w.drop (p + r) = (w.drop (p + r)).take (q - p) ++ w.drop (q + r) := by
    have h1 := List.take_append_drop (q - p) (w.drop (p + r))
    rw [List.drop_drop, show p + r + (q - p) = q + r by omega] at h1
    exact h1.symm
  rw [cutQuot_def, cutQuot_def, htake_q, hdrop_p, hshift, List.append_assoc]

theorem cutQuot_eq_succ_of_getElem_eq {w : List LevelTwoLetter} {r p : ℕ}
    (hp : p + 1 + r ≤ w.length)
    (heq : w[p]'(by omega) = w[p + r]'(by omega)) :
    cutQuot w r p = cutQuot w r (p + 1) := by
  have htake : w.take (p + 1) = w.take p ++ [w[p]'(by omega)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
  have hdrop : w.drop (p + r) = w[p + r]'(by omega) :: w.drop (p + 1 + r) := by
    rw [List.drop_eq_getElem_cons (by omega), show p + r + 1 = p + 1 + r by omega]
  rw [cutQuot_def, cutQuot_def, htake, hdrop, heq, List.append_assoc, List.singleton_append]

end ThreeOneThreeWords

section ShuffleIdentity

private lemma shuffle_zero_word3_sum (m : ℕ) (f : List LevelTwoLetter → MotivicEulerSum) :
    ((List.shuffleWords [.zero] (word3 m)).map f).sum =
      f (.zero :: word3 m) +
        (3 : ℚ) • ∑ α ∈ Finset.range m, f (word343 α (m - 1 - α)) := by
  induction m generalizing f with
  | zero =>
    simp [word3_zero]
  | succ m ih =>
    rw [word3_succ, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_cons_cons, List.shuffleWords_nil_left]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
    have ih' := ih (fun w ↦ f (.pos :: .zero :: .zero :: w))
    rw [ih', Finset.sum_range_succ']
    have h0 : f (.pos :: .zero :: .zero :: .zero :: word3 m) = f (word343 0 (m + 1 - 1 - 0)) := by
      simp [word343_def, word3_zero]
    have hs : ∀ α ∈ Finset.range m,
        f (.pos :: .zero :: .zero :: word343 α (m - 1 - α)) =
          f (word343 (α + 1) (m + 1 - 1 - (α + 1))) := by
      intro α _
      rw [word343_def, word343_def,
        show .pos :: .zero :: .zero :: (word3 α ++ [.pos, .zero, .zero, .zero] ++
            word3 (m - 1 - α)) =
          ([.pos, .zero, .zero] ++ word3 α) ++ [.pos, .zero, .zero, .zero] ++
            word3 (m - 1 - α) by rfl,
        ← word3_succ, show m + 1 - 1 - (α + 1) = m - 1 - α by omega]
    rw [Finset.sum_congr rfl hs, h0,
      show .zero :: .pos :: .zero :: .zero :: word3 m = .zero :: word3 (m + 1) by
        rw [word3_succ]; rfl]
    module

/-- Shuffle identity for $\zeta_1^{\mathfrak{m}}(3_m)$:
$\zeta_1^{\mathfrak{m}}(3_m) = -3 \sum_{\alpha = 0}^{m - 1} \zeta^{\mathfrak{m}}(3_\alpha, 4,
3_{m - 1 - \alpha})$. -/
theorem motivicMZV_one_three_eq_neg_three_sum (m : ℕ) :
    motivicMZV 1 (List.replicate m 3) (pos_replicate_three m) =
      (-3 : ℚ) • sumMotivicThreeFourThree m := by
  have h0 : motivicIterInt .zero [.zero] .pos = 0 :=
    motivicIterInt_replicate_eq_zero le_rfl LevelTwoLetter.isLevelOne_zero
  have hmul : motivicIterInt .zero [.zero] .pos * motivicIterInt .zero (word3 m) .pos = 0 := by
    rw [h0, zero_mul]
  rw [motivicIterInt_mul_eq_shuffle, shuffle_zero_word3_sum] at hmul
  have hl : motivicIterInt .zero (.zero :: word3 m) .pos =
      motivicMZV 1 (List.replicate m 3) (pos_replicate_three m) := by
    rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_replicate_three,
      List.replicate_one, List.singleton_append]
  have hr : ∑ α ∈ Finset.range m, motivicIterInt .zero (word343 α (m - 1 - α)) .pos =
      sumMotivicThreeFourThree m := by
    rw [sumMotivicThreeFourThree_def]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [motivicMZV_eq_eulerSum, motivicEulerSum_eq_iterInt, eulerWord_threeFourThree]
  rw [hl, hr] at hmul
  exact eq_neg_of_add_eq_zero_left hmul |>.trans (by simp [neg_smul])

end ShuffleIdentity

end Papers.arxiv_2309_06925
