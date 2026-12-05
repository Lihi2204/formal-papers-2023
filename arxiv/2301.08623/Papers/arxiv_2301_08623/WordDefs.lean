module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Word Definitions, Property M, and Matching Intervals

This module defines the symbolic objects of Dajani and Sanderson (arXiv:2301.08623):
lexicographical ordering (`seqLt`, `seqLe`), the shift map `shift`, admissible block words
`IsAdmissibleBlockForm` (`ℬ`) and uniqueness of block decomposition (`blockWord_injective`),
the companion map `phiWord` (`φ`), Property `M` (`HasPropertyM`, `ℳ`, `ℳ_U`), the valuation
`wordVal` / `seqVal`, matching intervals `matchingInterval` (`I_d`), `β`-cylinders `betaCyl`,
the cascade map `psiWord` (`ψ`), frequency parameters `XiWord`, `nCount`, `KConst`, and
Examples 2.1 and 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Set

/-! ### Sequences, shifts, and lexicographical ordering -/

/-- Embed a finite word `w ∈ ℤ*` into `ℤ^ℕ` by appending `0^∞`. -/
def padZero (w : List ℤ) : ℕ → ℤ := fun k => w.getD k 0

/-- Left shift `σ^k` on sequences `ℤ^ℕ`. -/
def shift (k : ℕ) (s : ℕ → ℤ) : ℕ → ℤ := fun n => s (n + k)

/-- Strict lexicographical order `≺` on `ℤ^ℕ`. -/
def seqLt (s t : ℕ → ℤ) : Prop :=
  ∃ k : ℕ, (∀ j < k, s j = t j) ∧ s k < t k

/-- Non-strict lexicographical order `⪯` on `ℤ^ℕ`. -/
def seqLe (s t : ℕ → ℤ) : Prop := s = t ∨ seqLt s t

/-- Entrywise negation `w̄ = -w` of a finite word. -/
def negWord (w : List ℤ) : List ℤ := w.map (- ·)

/-- Entrywise subtraction `w₁ - w₂` of equal-length words. -/
def subWord (w₁ w₂ : List ℤ) : List ℤ := List.zipWith (· - ·) w₁ w₂

lemma shift_zero (s : ℕ → ℤ) : shift 0 s = s := by
  ext n; simp [shift]

lemma shift_add (a b : ℕ) (s : ℕ → ℤ) : shift a (shift b s) = shift (a + b) s := by
  ext n; simp [shift, Nat.add_assoc, Nat.add_comm a b]

lemma padZero_append (u v : List ℤ) (k : ℕ) :
    padZero (u ++ v) k = if k < u.length then padZero u k else padZero v (k - u.length) := by
  unfold padZero
  simp only [List.getD_eq_getElem?_getD]
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h)]

lemma shift_padZero_append (u v : List ℤ) :
    shift u.length (padZero (u ++ v)) = padZero v := by
  ext n
  simp [shift, padZero_append]

lemma padZero_getD_eq_zero {w : List ℤ} {k : ℕ} (hk : w.length ≤ k) : padZero w k = 0 := by
  unfold padZero
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]
  rfl

lemma negWord_length (w : List ℤ) : (negWord w).length = w.length := List.length_map _

lemma negWord_negWord (w : List ℤ) : negWord (negWord w) = w := by
  simp [negWord]

lemma negWord_append (u v : List ℤ) : negWord (u ++ v) = negWord u ++ negWord v :=
  List.map_append

lemma padZero_negWord (w : List ℤ) (k : ℕ) : padZero (negWord w) k = -padZero w k := by
  unfold padZero negWord
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : w[k]? <;> simp

lemma seqLt_irrefl (s : ℕ → ℤ) : ¬seqLt s s := by
  rintro ⟨k, _, hk⟩; exact lt_irrefl _ hk

lemma seqLt_asymm {s t : ℕ → ℤ} (h : seqLt s t) : ¬seqLt t s := by
  rintro ⟨k', hk', hlt'⟩
  rcases h with ⟨k, hk, hlt⟩
  rcases lt_trichotomy k k' with h1 | rfl | h1
  · have := hk' k h1; omega
  · omega
  · have := hk k' h1; omega

lemma seqLt_trans {s t u : ℕ → ℤ} (h1 : seqLt s t) (h2 : seqLt t u) : seqLt s u := by
  rcases h1 with ⟨k1, hk1, hlt1⟩
  rcases h2 with ⟨k2, hk2, hlt2⟩
  rcases lt_trichotomy k1 k2 with h | rfl | h
  · exact ⟨k1, fun j hj => (hk1 j hj).trans (hk2 j (hj.trans h)), by rw [← hk2 k1 h]; exact hlt1⟩
  · exact ⟨k1, fun j hj => (hk1 j hj).trans (hk2 j hj), hlt1.trans hlt2⟩
  · exact ⟨k2, fun j hj => (hk1 j (hj.trans h)).trans (hk2 j hj), by rw [hk1 k2 h]; exact hlt2⟩

lemma seqLt_trichotomy (s t : ℕ → ℤ) : seqLt s t ∨ s = t ∨ seqLt t s := by
  by_cases heq : s = t
  · exact Or.inr (Or.inl heq)
  · have hne : ∃ k, s k ≠ t k := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    classical
    let k := Nat.find hne
    have hk_ne : s k ≠ t k := Nat.find_spec hne
    have hk_eq : ∀ j < k, s j = t j := fun j hj => by
      by_contra h; exact Nat.find_min hne hj h
    rcases lt_or_gt_of_ne hk_ne with hlt | hgt
    · exact Or.inl ⟨k, hk_eq, hlt⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj => (hk_eq j hj).symm, hgt⟩)

lemma seqLe_refl (s : ℕ → ℤ) : seqLe s s := Or.inl rfl

lemma seqLe_trans {s t u : ℕ → ℤ} (h1 : seqLe s t) (h2 : seqLe t u) : seqLe s u := by
  rcases h1 with rfl | h1
  · exact h2
  · rcases h2 with rfl | h2
    · exact Or.inr h1
    · exact Or.inr (seqLt_trans h1 h2)

lemma seqLe_antisymm {s t : ℕ → ℤ} (h1 : seqLe s t) (h2 : seqLe t s) : s = t := by
  rcases h1 with rfl | h1
  · rfl
  · rcases h2 with rfl | h2
    · rfl
    · exact absurd h2 (seqLt_asymm h1)

lemma not_seqLe_iff_seqLt {s t : ℕ → ℤ} : ¬seqLe s t ↔ seqLt t s := by
  constructor
  · intro h
    rcases seqLt_trichotomy s t with h1 | rfl | h1
    · exact absurd (Or.inr h1) h
    · exact absurd (Or.inl rfl) h
    · exact h1
  · rintro h (rfl | h')
    · exact seqLt_irrefl _ h
    · exact seqLt_asymm h h'

lemma not_seqLt_iff_seqLe {s t : ℕ → ℤ} : ¬seqLt s t ↔ seqLe t s := by
  rw [← not_not (a := seqLe t s), not_seqLe_iff_seqLt]

lemma seqLt_of_append {u v₁ v₂ : List ℤ} (h : seqLt (padZero v₁) (padZero v₂)) :
    seqLt (padZero (u ++ v₁)) (padZero (u ++ v₂)) := by
  rcases h with ⟨k, hk, hlt⟩
  refine ⟨u.length + k, fun j hj => ?_, ?_⟩
  · simp only [padZero_append]
    split_ifs with hju
    · rfl
    · exact hk (j - u.length) (by omega)
  · simp only [padZero_append, show ¬(u.length + k < u.length) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left]
    exact hlt

lemma seqLe_of_append {u v₁ v₂ : List ℤ} (h : seqLe (padZero v₁) (padZero v₂)) :
    seqLe (padZero (u ++ v₁)) (padZero (u ++ v₂)) := by
  rcases h with heq | hlt
  · left
    ext k
    simp only [padZero_append]
    split_ifs with hju
    · rfl
    · exact congrFun heq (k - u.length)
  · exact Or.inr (seqLt_of_append hlt)

/-! ### Admissible block form `ℬ`, companion map `φ`, and Property `M` -/

/-- The three elementary blocks `w_0 = 00`, `w_1 = 001`, `w_2 = 01`. -/
def wBlock : Fin 3 → List ℤ
  | ⟨0, _⟩ => [0, 0]
  | ⟨1, _⟩ => [0, 0, 1]
  | ⟨2, _⟩ => [0, 1]

/-- The dual block map `i ↦ 2 - i` on `{0, 1, 2}`. -/
def dualBlock : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩

/-- The terminal digit `1 - i_n / 2` for `i_n ∈ {0, 2}`. -/
def blockEndDigit (i : Fin 3) : ℤ := if i.1 = 0 then 1 else 0

lemma dualBlock_dualBlock (i : Fin 3) : dualBlock (dualBlock i) = i := by
  fin_cases i <;> rfl

lemma wBlock_length_dual (i : Fin 3) : (wBlock (dualBlock i)).length = (wBlock i).length := by
  fin_cases i <;> rfl

/-- Construct the word `1 w_{i_1} ⋯ w_{i_n} (1 - i_n / 2)` from a nonempty block list. -/
def blockWord (bs : List (Fin 3)) : List ℤ :=
  [1] ++ bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)]

/-- Admissibility condition on a block index list `i_1, …, i_n` (Definition 2.2). -/
def ValidBlocks (bs : List (Fin 3)) : Prop :=
  ∃ hne : bs ≠ [], bs.getLast hne ≠ 1 ∧ (2 ≤ bs.length → bs.head hne = 2)

/-- Definition 2.2: admissible block form `ℬ`. -/
def IsAdmissibleBlockForm (d : List ℤ) : Prop :=
  d = [1, 0] ∨ ∃ bs : List (Fin 3), ValidBlocks bs ∧ d = blockWord bs

/-- Computable parser recovering `bs` from the tail `bs.flatMap wBlock ++ [endDigit]`. -/
def parseBlockTail : List ℤ → Option (List (Fin 3))
  | [0, 0, 1] => some [0]
  | [0, 1, 0] => some [2]
  | 0 :: 1 :: rest => (parseBlockTail rest).map (2 :: ·)
  | 0 :: 0 :: 1 :: rest => (parseBlockTail rest).map (1 :: ·)
  | 0 :: 0 :: 0 :: rest => (parseBlockTail (0 :: rest)).map (0 :: ·)
  | _ => none

/-- Computable parser recovering `bs` from `blockWord bs`. -/
def parseBlocks : List ℤ → Option (List (Fin 3))
  | 1 :: rest => parseBlockTail rest
  | _ => none

private lemma blockTail_head_zero {bs : List (Fin 3)} (hne : bs ≠ []) :
    ∃ x y ys, bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)] = 0 :: x :: y :: ys := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs' =>
    fin_cases b
    · cases h : bs'.flatMap wBlock ++ [blockEndDigit ((0 :: bs').getLastD 0)] with
      | nil => exfalso; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
      | cons z zs => exact ⟨0, z, zs, congrArg (0 :: 0 :: ·) h⟩
    · exact ⟨0, 1, bs'.flatMap wBlock ++ [blockEndDigit ((1 :: bs').getLastD 0)], rfl⟩
    · cases h : bs'.flatMap wBlock ++ [blockEndDigit ((2 :: bs').getLastD 0)] with
      | nil => exfalso; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) h
      | cons z zs => exact ⟨1, z, zs, congrArg (0 :: 1 :: ·) h⟩

lemma parseBlockTail_eq {bs : List (Fin 3)} (hne : bs ≠ []) (hlast : bs.getLast hne ≠ 1) :
    parseBlockTail (bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)]) = some bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs' ih =>
    cases bs' with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      fin_cases b
      · rfl
      · exact absurd rfl hlast
      · rfl
    | cons b' bs'' =>
      have hne' : b' :: bs'' ≠ [] := List.cons_ne_nil _ _
      have hlast' : (b' :: bs'').getLast hne' ≠ 1 := by
        simpa [List.getLast_cons hne'] using hlast
      have hgetLastD : (b :: b' :: bs'').getLastD 0 = (b' :: bs'').getLastD 0 := by
        simp [List.getLastD]
      rw [hgetLastD]
      have ih' := ih hne' hlast'
      obtain ⟨x, y, ys, ht⟩ := blockTail_head_zero hne'
      fin_cases b
      · change parseBlockTail (0 :: 0 :: ((b' :: bs'').flatMap wBlock ++
          [blockEndDigit ((b' :: bs'').getLastD 0)])) = some (0 :: b' :: bs'')
        rw [ht]
        change (parseBlockTail (0 :: x :: y :: ys)).map (0 :: ·) = some (0 :: b' :: bs'')
        rw [← ht, ih']; rfl
      · change parseBlockTail (0 :: 0 :: 1 :: ((b' :: bs'').flatMap wBlock ++
          [blockEndDigit ((b' :: bs'').getLastD 0)])) = some (1 :: b' :: bs'')
        rw [ht]
        change (parseBlockTail (0 :: x :: y :: ys)).map (1 :: ·) = some (1 :: b' :: bs'')
        rw [← ht, ih']; rfl
      · change parseBlockTail (0 :: 1 :: ((b' :: bs'').flatMap wBlock ++
          [blockEndDigit ((b' :: bs'').getLastD 0)])) = some (2 :: b' :: bs'')
        rw [ht]
        change (parseBlockTail (0 :: x :: y :: ys)).map (2 :: ·) = some (2 :: b' :: bs'')
        rw [← ht, ih']; rfl

lemma parseBlocks_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    parseBlocks (blockWord bs) = some bs := by
  rcases hbs with ⟨hne, hlast, _⟩
  exact parseBlockTail_eq hne hlast

/-- Uniqueness of the admissible block decomposition (Section 2.2). -/
theorem blockWord_injective {bs₁ bs₂ : List (Fin 3)} (h₁ : ValidBlocks bs₁)
    (h₂ : ValidBlocks bs₂) (heq : blockWord bs₁ = blockWord bs₂) : bs₁ = bs₂ := by
  have h := congrArg parseBlocks heq
  rw [parseBlocks_blockWord h₁, parseBlocks_blockWord h₂] at h
  exact Option.some.inj h

lemma blockWord_length_ge_four {bs : List (Fin 3)} (hne : bs ≠ []) :
    4 ≤ (blockWord bs).length := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs' =>
    fin_cases b <;> simp [blockWord, wBlock]

lemma blockWord_ne_one_zero {bs : List (Fin 3)} (hne : bs ≠ []) : blockWord bs ≠ [1, 0] := by
  intro h
  have hlen := blockWord_length_ge_four hne
  rw [h] at hlen
  norm_num at hlen

/-- The companion word `φ(d)` for `d` constructed from block list `bs`. -/
def phiBlocks (bs : List (Fin 3)) : List ℤ :=
  negWord ([0] ++ bs.flatMap (fun i => wBlock (dualBlock i)) ++
    [blockEndDigit (dualBlock (bs.getLastD 0))])

/-- The map `φ : ℬ → {0, -1}*` (Section 2.2). -/
def phiWord (d : List ℤ) : List ℤ :=
  if d = [1, 0] then [0, -1]
  else match parseBlocks d with
    | some bs => phiBlocks bs
    | none => []

lemma phiWord_one_zero : phiWord [1, 0] = [0, -1] := rfl

lemma phiWord_blockWord {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    phiWord (blockWord bs) = phiBlocks bs := by
  simp [phiWord, blockWord_ne_one_zero hbs.1, parseBlocks_blockWord hbs]

lemma phiWord_length {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    (phiWord d).length = d.length := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · rfl
  · rw [phiWord_blockWord hbs]
    simp only [phiBlocks, blockWord, negWord_length, List.length_append, List.length_cons,
      List.length_nil, List.length_flatMap]
    congr 2
    congr 1
    exact List.map_congr_left (fun i _ => wBlock_length_dual i)

/-- Definition 2.3 (`property_M`): Property `M` and the collection `ℳ`. -/
def HasPropertyM (d : List ℤ) : Prop :=
  IsAdmissibleBlockForm d ∧
    ∀ j : ℕ, seqLe (shift j (padZero d)) (padZero d) ∧
      seqLe (shift j (padZero (negWord (phiWord d)))) (padZero d)

/-- The collection `ℳ_U = ℳ \ {10, 1001}` of unexceptional words satisfying Property `M`. -/
def IsUnexceptionalM (d : List ℤ) : Prop :=
  HasPropertyM d ∧ d ≠ [1, 0] ∧ d ≠ [1, 0, 0, 1]

/-! ### Valuation function `v`, matching intervals `I_d`, cylinders, cascades, and frequency data -/

/-- The valuation `v(w) = ∑_{j=1}^k w_j / β^j` of a finite word `w ∈ ℤ*`. -/
noncomputable def wordVal (w : List ℤ) : ℝ :=
  ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) / β ^ (i + 1)

/-- The valuation `v((w_j)_{j ≥ 1}) = ∑_{j ≥ 1} w_j / β^j` of a sequence. -/
noncomputable def seqVal (s : ℕ → ℤ) : ℝ :=
  ∑' i : ℕ, (s i : ℝ) / β ^ (i + 1)

lemma wordVal_nil : wordVal [] = 0 := by simp [wordVal]

lemma wordVal_singleton (a : ℤ) : wordVal [a] = (a : ℝ) / β := by
  simp [wordVal]

lemma wordVal_append (u v : List ℤ) :
    wordVal (u ++ v) = wordVal u + (1 / β ^ u.length) * wordVal v := by
  unfold wordVal
  rw [List.length_append, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hlt : i < u.length := Finset.mem_range.mp hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · refine Finset.sum_congr rfl fun i hi => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
    have hβ : β ≠ 0 := β_ne_zero
    rw [show u.length + i + 1 = u.length + (i + 1) by omega, pow_add]
    field_simp

lemma wordVal_cons (a : ℤ) (v : List ℤ) :
    wordVal (a :: v) = (a : ℝ) / β + (1 / β) * wordVal v := by
  simpa [wordVal_singleton] using wordVal_append [a] v

lemma wordVal_negWord (w : List ℤ) : wordVal (negWord w) = -wordVal w := by
  unfold wordVal negWord
  rw [List.length_map, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < w.length := Finset.mem_range.mp hi
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some, Int.cast_neg, neg_div]

lemma wordVal_subWord {u v : List ℤ} (h : u.length = v.length) :
    wordVal (subWord u v) = wordVal u - wordVal v := by
  unfold wordVal subWord
  rw [List.length_zipWith, h, min_self, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < v.length := Finset.mem_range.mp hi
  have hltu : i < u.length := h ▸ hlt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hltu, List.getElem?_eq_getElem hlt]
  simp [sub_div]

lemma wordVal_eq_seqVal_padZero (w : List ℤ) : wordVal w = seqVal (padZero w) := by
  unfold wordVal seqVal
  rw [tsum_eq_sum (s := Finset.range w.length)]
  · rfl
  · intro i hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [padZero_getD_eq_zero hi]; simp

/-- Lower endpoint `α_d^-` of the matching interval `I_d` (Equation (9)). -/
noncomputable def alphaMinus (d : List ℤ) : ℝ :=
  if d = [1, 0] then 1 + 1 / β ^ 2
  else (β ^ d.length + β ^ (d.getLastD 0).toNat) /
    (β ^ d.length * wordVal d + β ^ (d.getLastD 0).toNat)

/-- Upper endpoint `α_d^+` of the matching interval `I_d` (Equation (9)). -/
noncomputable def alphaPlus (d : List ℤ) : ℝ :=
  if d = [1, 0] then β
  else (β ^ d.length - β ^ (1 - (d.getLastD 0).toNat)) /
    (β ^ d.length * wordVal d - β ^ (1 - (d.getLastD 0).toNat))

/-- Matching interval `I_d` (Equation (9)): `(1 + 1/β^2, β]` for `10` and `(α_d^-, α_d^+)` else. -/
noncomputable def matchingInterval (d : List ℤ) : Set ℝ :=
  if d = [1, 0] then Ioc (alphaMinus d) (alphaPlus d)
  else Ioo (alphaMinus d) (alphaPlus d)

/-- Cylinder set `Δ(u)` of points in `[0, 1]` whose `β`-expansion begins with `u`. -/
def betaCyl (u : List ℤ) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∀ i < u.length, bSeq x i = u.getD i 0}

/-- The cascade map `ψ : ℳ_U → {0, 1}*` (Section 2.3). -/
def psiWord (d : List ℤ) : List ℤ :=
  let ebar := negWord (phiWord d)
  if d.getLastD 0 = 0 then d ++ ebar else d ++ ebar.tail

/-- Block substitution `ξ : {w_0, w_1, w_2} → {02, 030}` (Section 3.2). -/
def xiBlock : Fin 3 → List ℤ
  | ⟨0, _⟩ => [0, 2]
  | ⟨1, _⟩ => [0, 3, 0]
  | ⟨2, _⟩ => [0, 2]

/-- The map `Ξ : ℳ → {0, 1, 2, 3}*` (Section 3.2). -/
def XiWord (d : List ℤ) : List ℤ :=
  if d = [1, 0] then [1, 0, 1]
  else match parseBlocks d with
    | some bs => [1] ++ bs.flatMap xiBlock ++ [0, 1]
    | none => []

/-- The signed digit-count difference `𝔫(d)` (Equation (16)). -/
def nCount (d : List ℤ) : ℤ :=
  ((d.count 1 : ℕ) : ℤ) - (((phiWord d).count (-1) : ℕ) : ℤ)

/-- The constant `K_d` appearing in the explicit frequency formula (Section 3.2). -/
noncomputable def KConst (d : List ℤ) : ℝ :=
  (∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1), wordVal (d.take t)) -
  (∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
    (1 + wordVal ((phiWord d).take t)))

/-! ### Examples 2.1 and 2.2 -/

/-- Example 2.1 (first part): `10100001001 = 1 w_2 w_0 w_1 w_0 1 ∈ ℬ`. -/
theorem example_adm_block_form_mem :
    IsAdmissibleBlockForm [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] := by
  right
  refine ⟨[2, 0, 1, 0], ⟨by decide, by decide, fun _ => rfl⟩, ?_⟩
  decide

/-- Example 2.1 (second part): `1010001 ∉ ℬ`. -/
theorem example_adm_block_form_not_mem :
    ¬IsAdmissibleBlockForm [1, 0, 1, 0, 0, 0, 1] := by
  rintro (h | ⟨bs, hbs, heq⟩)
  · simp at h
  · have hp := parseBlocks_blockWord hbs
    rw [← heq] at hp
    have hnone : parseBlocks [1, 0, 1, 0, 0, 0, 1] = none := rfl
    rw [hnone] at hp
    cases hp

/-- Example 2.2: `φ(10100001001) = -(00001001010)` and `10100001001 ∈ ℳ`. -/
theorem example_property_M :
    phiWord [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] =
      negWord [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] ∧
    HasPropertyM [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] := by
  have hphi : phiWord [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1] =
      negWord [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0] := by decide
  refine ⟨hphi, example_adm_block_form_mem, fun j => ?_⟩
  rw [hphi, negWord_negWord]
  set d : List ℤ := [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1]
  set e : List ℤ := [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0]
  have hle_zero (w : List ℤ) (hw : w.length ≤ j) : seqLe (shift j (padZero w)) (padZero d) := by
    right; refine ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), ?_⟩
    have h0 : padZero w (0 + j) = 0 := padZero_getD_eq_zero (by omega)
    simp only [shift, h0]
    decide
  have hcheck (w : List ℤ) (hwlen : w.length = 11)
      (hfin : ∀ j < 11, (∀ k < 11, w.getD (k + j) 0 = d.getD k 0) ∨
        ∃ k < 11, (∀ i < k, w.getD (i + j) 0 = d.getD i 0) ∧ w.getD (k + j) 0 < d.getD k 0) :
      seqLe (shift j (padZero w)) (padZero d) := by
    by_cases hj : j < 11
    · rcases hfin j hj with hall | ⟨k, _, hpre, hlt⟩
      · left; ext k
        by_cases hk : k < 11
        · exact hall k hk
        · simp [shift, padZero_getD_eq_zero (show w.length ≤ k + j by omega),
            padZero_getD_eq_zero (show d.length ≤ k by simp [d]; omega)]
      · exact Or.inr ⟨k, hpre, hlt⟩
    · exact hle_zero w (by omega)
  constructor
  · exact hcheck d rfl (by decide)
  · exact hcheck e rfl (by decide)

/-! ### Definitional unfolding API -/

lemma padZero_def (w : List ℤ) (k : ℕ) : padZero w k = w.getD k 0 := rfl

lemma shift_def (k : ℕ) (s : ℕ → ℤ) (n : ℕ) : shift k s n = s (n + k) := rfl

lemma seqLt_def (s t : ℕ → ℤ) :
    seqLt s t ↔ ∃ k : ℕ, (∀ j < k, s j = t j) ∧ s k < t k := Iff.rfl

lemma seqLe_def (s t : ℕ → ℤ) : seqLe s t ↔ s = t ∨ seqLt s t := Iff.rfl

lemma negWord_def (w : List ℤ) : negWord w = w.map (- ·) := rfl

lemma subWord_def (w₁ w₂ : List ℤ) : subWord w₁ w₂ = List.zipWith (· - ·) w₁ w₂ := rfl

lemma wBlock_zero : wBlock 0 = [0, 0] := rfl

lemma wBlock_one : wBlock 1 = [0, 0, 1] := rfl

lemma wBlock_two : wBlock 2 = [0, 1] := rfl

lemma dualBlock_zero : dualBlock 0 = 2 := rfl

lemma dualBlock_one : dualBlock 1 = 1 := rfl

lemma dualBlock_two : dualBlock 2 = 0 := rfl

lemma blockEndDigit_def (i : Fin 3) : blockEndDigit i = if i.1 = 0 then 1 else 0 := rfl

lemma blockEndDigit_zero : blockEndDigit 0 = 1 := rfl

lemma blockEndDigit_two : blockEndDigit 2 = 0 := rfl

lemma blockWord_def (bs : List (Fin 3)) :
    blockWord bs = [1] ++ bs.flatMap wBlock ++ [blockEndDigit (bs.getLastD 0)] := rfl

lemma phiBlocks_def (bs : List (Fin 3)) :
    phiBlocks bs =
      negWord ([0] ++ bs.flatMap (fun i => wBlock (dualBlock i)) ++
        [blockEndDigit (dualBlock (bs.getLastD 0))]) := rfl

lemma wordVal_def (w : List ℤ) :
    wordVal w = ∑ i ∈ Finset.range w.length, (w.getD i 0 : ℝ) / β ^ (i + 1) := rfl

lemma seqVal_def (s : ℕ → ℤ) : seqVal s = ∑' i : ℕ, (s i : ℝ) / β ^ (i + 1) := rfl

lemma alphaMinus_def (d : List ℤ) :
    alphaMinus d =
      if d = [1, 0] then 1 + 1 / β ^ 2
      else (β ^ d.length + β ^ (d.getLastD 0).toNat) /
        (β ^ d.length * wordVal d + β ^ (d.getLastD 0).toNat) := rfl

lemma alphaPlus_def (d : List ℤ) :
    alphaPlus d =
      if d = [1, 0] then β
      else (β ^ d.length - β ^ (1 - (d.getLastD 0).toNat)) /
        (β ^ d.length * wordVal d - β ^ (1 - (d.getLastD 0).toNat)) := rfl

lemma matchingInterval_def (d : List ℤ) :
    matchingInterval d =
      if d = [1, 0] then Ioc (alphaMinus d) (alphaPlus d)
      else Ioo (alphaMinus d) (alphaPlus d) := rfl

lemma betaCyl_def (u : List ℤ) :
    betaCyl u = {x ∈ Icc (0 : ℝ) 1 | ∀ i < u.length, bSeq x i = u.getD i 0} := rfl

lemma psiWord_def (d : List ℤ) :
    psiWord d =
      if d.getLastD 0 = 0 then d ++ negWord (phiWord d)
      else d ++ (negWord (phiWord d)).tail := rfl

lemma xiBlock_zero : xiBlock 0 = [0, 2] := rfl

lemma xiBlock_one : xiBlock 1 = [0, 3, 0] := rfl

lemma xiBlock_two : xiBlock 2 = [0, 2] := rfl

lemma XiWord_def (d : List ℤ) :
    XiWord d =
      if d = [1, 0] then [1, 0, 1]
      else match parseBlocks d with
        | some bs => [1] ++ bs.flatMap xiBlock ++ [0, 1]
        | none => [] := rfl

lemma nCount_def (d : List ℤ) :
    nCount d = ((d.count 1 : ℕ) : ℤ) - (((phiWord d).count (-1) : ℕ) : ℤ) := rfl

lemma KConst_def (d : List ℤ) :
    KConst d =
      (∑ t ∈ (Finset.range d.length).filter (fun t => d.getD t 0 = 1), wordVal (d.take t)) -
      (∑ t ∈ (Finset.range d.length).filter (fun t => (phiWord d).getD t 0 = -1),
        (1 + wordVal ((phiWord d).take t))) := rfl

end Papers.arxiv_2301_08623

