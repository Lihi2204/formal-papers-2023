module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Marjan Kaedi, Mahdi
   Kalbasi, "Random generation of group elements using combinatorial group theory and automata
   theory, along with a hardware example", arXiv:2311.16347 (v1),
   https://arxiv.org/abs/2311.16347v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2311_16347.MinimalDFA
public import Papers.arxiv_2311_16347.WordGroup

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.WellFoundedSet

/-!
# Canonical Transposition Words, Minimum Swap Length, and Expected Length in `S_n`

This module formalizes the canonical-form theorem for the symmetric group `S_n` over the alphabet
of all transpositions, the minimum-length corollary, and the exact expected minimum number of
transpositions `n - H_n` under standard Lean axioms:

1. **Transposition symbol order `<_s` and induced word order `<_w`**: the wrapper `TranspSym n`
   around `TranspIndex n` equipped with the linear order
   `a < b ↔ a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst < b.fst)`, its connection to `ShortlexLt` and
   `IsCanonicalWord` on signed words `List (TranspSym n × Bool)`, and positive-word reduction
   eliminating formal inverse letters `(a, false)` using `(Equiv.swap i j)⁻¹ = Equiv.swap i j`.
2. **Proof of the canonical-form theorem via Remarks (a)–(e)**: substring non-canonicity under
   strictly smaller equivalent replacements, three-case reduction of `(j, k)(h, i)` when `i < k`,
   reduction of equal-row pairs `(j, k)(h, k)`, strict increase `k < i` of adjacent second
   coordinates in canonical words, and exact identification of `symmCanonicalLanguage n` with the
   canonical forms of `S_n` (`1 ≤ n`).
3. **Minimum transposition length and expected value `n - H_n`**: minimum length of accepted words
   in `symmCanonicalLanguage n` among all equivalent signed words and among all swap factorizations
   in `Equiv.Perm (Fin n)`, equality `minSwapLength σ = w.length` on `symmCanonicalLanguage n`,
   the inductive sum recurrence `S(n + 1) = (n + 1) S(n) + n · n!`, and the closed form
   `(∑ σ : Equiv.Perm (Fin n), (minSwapLength σ : ℝ)) / n! = n - harmonic n`.

## Main declarations

* `Papers.arxiv_2311_16347.TranspSym`, `Papers.arxiv_2311_16347.TranspSymbolLt`,
  `Papers.arxiv_2311_16347.TranspWordLt`, `Papers.arxiv_2311_16347.transpSymToPerm`,
  `Papers.arxiv_2311_16347.toSymWord`: transposition symbols ordered by `<_s` and induced
  shortlex word order `<_w`.
* `Papers.arxiv_2311_16347.not_isCanonicalWord_of_sublist_shortlexLt`,
  `Papers.arxiv_2311_16347.exists_lt_equiv_of_snd_gt`,
  `Papers.arxiv_2311_16347.exists_lt_equiv_of_snd_eq`,
  `Papers.arxiv_2311_16347.snd_lt_of_adjacent_in_canonicalWord`: the four structural remarks on
  subwords of canonical transposition words.
* `Papers.arxiv_2311_16347.isCanonicalWord_of_mem_symmCanonicalLanguage`,
  `Papers.arxiv_2311_16347.shortlexLt_of_mem_symmCanonicalLanguage`,
  `Papers.arxiv_2311_16347.transpWordLt_of_mem_symmCanonicalLanguage`,
  `Papers.arxiv_2311_16347.symmCanonicalLanguage_iff_isCanonicalWord`,
  `Papers.arxiv_2311_16347.isCanonicalWord_iff_mem_image_symmCanonicalLanguage`: characterization
  of `symmCanonicalLanguage n` as the canonical representative system of `S_n`.
* `Papers.arxiv_2311_16347.canonical_length_le_of_wordEquiv`,
  `Papers.arxiv_2311_16347.canonical_length_le_of_isSwap_prod`: minimum length of accepted words
  in `symmCanonicalLanguage n`.
* `Papers.arxiv_2311_16347.minSwapLength`,
  `Papers.arxiv_2311_16347.minSwapLength_eq_canonicalLength`,
  `Papers.arxiv_2311_16347.expected_canonicalWord_length`,
  `Papers.arxiv_2311_16347.expected_minSwapLength`: intrinsic minimum swap length on
  `Equiv.Perm (Fin n)` and expected minimum swap length `n - H_n`.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 3.1, Theorem `\ref{remarks}` statement (`lines 799-803`): `TranspSym`,
    `TranspSymbolLt`, `instLinearOrderTranspSym`, `TranspWordLt`, `transpSymToPerm`, `toSymWord`,
    `shortlexLt_of_mem_symmCanonicalLanguage`, `transpWordLt_of_mem_symmCanonicalLanguage`,
    `symmCanonicalLanguage_iff_isCanonicalWord`,
    `isCanonicalWord_iff_mem_image_symmCanonicalLanguage`.
  - Proof of Theorem `\ref{remarks}`, Remarks (a)–(e) (`lines 804-839`):
    `not_isCanonicalWord_of_sublist_shortlexLt`, `exists_lt_equiv_of_snd_gt`,
    `exists_transpWordLt_of_snd_gt`, `wordEquiv_and_lt_of_fst_lt_of_snd_eq`,
    `exists_lt_equiv_of_snd_eq`, `snd_lt_of_adjacent_in_canonicalWord`,
    `exists_adjacent_snd_eq_or_gt_of_not_mem_symmCanonicalLanguage`,
    `mem_symmCanonicalLanguage_of_isCanonicalWord`,
    `isCanonicalWord_of_mem_symmCanonicalLanguage`.
  - Section 3.1, Corollary `\ref{minimum_length}` (`lines 841-843`):
    `canonical_length_le_of_wordEquiv_sym`, `canonical_length_le_of_wordEquiv`,
    `canonical_length_le_of_isSwap_prod`.
  - Section 3.1, Theorem `\ref{expected}` (`lines 844-846`) and Corollary `\ref{avg_length}`
    (`lines 847-849`): `minSwapLength`, `swapLengthSet_nonempty`,
    `minSwapLength_eq_canonicalLength`, `minSwapLength_eq_symmCanonicalWord_length`,
    `sum_canonicalWord_length_succ`, `expected_canonicalWord_length`, `expected_minSwapLength`.

## Formalization Notes

None; as in `MinimalDFA.lean`, the bijection between `symmCanonicalLanguage n` and canonical words
of `S_n` holds for `1 ≤ n` (`symmCanonicalLanguage 0 = ∅` whereas `[]` is the unique word on the
empty alphabet at `n = 0`), while `shortlexLt_of_mem_symmCanonicalLanguage`,
`canonical_length_le_of_wordEquiv`, `canonical_length_le_of_isSwap_prod`, and
`expected_minSwapLength` hold unconditionally for all `n : ℕ`.
-/

public section

namespace Papers.arxiv_2311_16347

section TranspositionOrder

/-- Transposition generator symbol `a_{h, i}` (`0 ≤ h < i < n`), wrapping `TranspIndex n` so that
it carries the linear symbol order `<_s` comparing the second coordinate first and then the first
coordinate. -/
@[ext]
structure TranspSym (n : ℕ) where
  /-- Underlying 0-indexed transposition index `(h, i)` with `h < i`. -/
  toIndex : TranspIndex n

/-- First coordinate `h` of a transposition symbol `a_{h, i}`. -/
def TranspSym.fst {n : ℕ} (a : TranspSym n) : Fin n :=
  a.toIndex.1.1

/-- Second coordinate `i` of a transposition symbol `a_{h, i}`. -/
def TranspSym.snd {n : ℕ} (a : TranspSym n) : Fin n :=
  a.toIndex.1.2

@[simp, grind =]
theorem TranspSym.fst_mk {n : ℕ} (e : TranspIndex n) : (TranspSym.mk e).fst = e.1.1 := by rfl

@[simp, grind =]
theorem TranspSym.snd_mk {n : ℕ} (e : TranspIndex n) : (TranspSym.mk e).snd = e.1.2 := by rfl

/-- Every transposition symbol `a_{h, i}` satisfies `h < i`. -/
theorem TranspSym.fst_lt_snd {n : ℕ} (a : TranspSym n) : a.fst < a.snd :=
  a.toIndex.2

/-- Two transposition symbols are equal iff both coordinates coincide. -/
theorem TranspSym.ext_coords {n : ℕ} {a b : TranspSym n}
    (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) : a = b :=
  TranspSym.ext (Subtype.ext (Prod.ext h₁ h₂))

/-- Canonical equivalence between `TranspIndex n` and `TranspSym n`. -/
def transpIndexEquivSym (n : ℕ) : TranspIndex n ≃ TranspSym n where
  toFun := TranspSym.mk
  invFun := TranspSym.toIndex
  left_inv _ := rfl
  right_inv _ := rfl

/-- Decidable equality on `TranspSym n`. -/
instance instDecidableEqTranspSym (n : ℕ) : DecidableEq (TranspSym n) :=
  fun a b ↦ decidable_of_iff (a.toIndex = b.toIndex) TranspSym.ext_iff.symm

/-- `Fintype` instance on `TranspSym n`. -/
instance instFintypeTranspSym (n : ℕ) : Fintype (TranspSym n) :=
  Fintype.ofEquiv (TranspIndex n) (transpIndexEquivSym n)

/-- The symbol order `<_s` directly on `TranspIndex n`:
`(h, i) <_s (j, k)` iff `i < k ∨ (i = k ∧ h < j)`. -/
def TranspSymbolLt {n : ℕ} (x y : TranspIndex n) : Prop :=
  x.1.2 < y.1.2 ∨ (x.1.2 = y.1.2 ∧ x.1.1 < y.1.1)

/-- Definitional unfolding of `TranspSymbolLt`. -/
theorem transpSymbolLt_def {n : ℕ} (x y : TranspIndex n) :
    TranspSymbolLt x y = (x.1.2 < y.1.2 ∨ (x.1.2 = y.1.2 ∧ x.1.1 < y.1.1)) := by rfl

/-- Characterization of `TranspSymbolLt`. -/
@[simp, grind =]
theorem transpSymbolLt_iff {n : ℕ} {x y : TranspIndex n} :
    TranspSymbolLt x y ↔ x.1.2 < y.1.2 ∨ (x.1.2 = y.1.2 ∧ x.1.1 < y.1.1) := by rfl

/-- Linear order `<_s` on `TranspSym n`: `a < b` iff
`a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst < b.fst)`. -/
instance instLinearOrderTranspSym (n : ℕ) : LinearOrder (TranspSym n) :=
  LinearOrder.lift' (fun a : TranspSym n ↦ toLex (a.snd, a.fst)) fun a b h ↦ by
    have hp : (a.snd, a.fst) = (b.snd, b.fst) := congrArg ofLex h
    exact TranspSym.ext_coords (Prod.ext_iff.mp hp).2 (Prod.ext_iff.mp hp).1

/-- Explicit formula for `<` on `TranspSym n`. -/
@[simp, grind =]
theorem TranspSym.lt_iff {n : ℕ} {a b : TranspSym n} :
    a < b ↔ a.snd < b.snd ∨ (a.snd = b.snd ∧ a.fst < b.fst) := by
  change toLex (a.snd, a.fst) < toLex (b.snd, b.fst) ↔ _
  simp [Prod.Lex.toLex_lt_toLex]

/-- `<` on wrapped `TranspIndex n` agrees with `TranspSymbolLt`. -/
@[grind =]
theorem TranspSym.mk_lt_mk_iff {n : ℕ} {x y : TranspIndex n} :
    TranspSym.mk x < TranspSym.mk y ↔ TranspSymbolLt x y := by
  simp [TranspSym.lt_iff, transpSymbolLt_iff]

/-- Induced shortlex word order `<_w` on positive transposition words `List (TranspIndex n)`. -/
def TranspWordLt {n : ℕ} (u v : List (TranspIndex n)) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex TranspSymbolLt u v)

/-- Definitional unfolding of `TranspWordLt`. -/
theorem transpWordLt_def {n : ℕ} (u v : List (TranspIndex n)) :
    TranspWordLt u v =
      (u.length < v.length ∨ (u.length = v.length ∧ List.Lex TranspSymbolLt u v)) := by rfl

/-- Characterization of `TranspWordLt`. -/
@[simp, grind =]
theorem transpWordLt_iff {n : ℕ} {u v : List (TranspIndex n)} :
    TranspWordLt u v ↔
      u.length < v.length ∨ (u.length = v.length ∧ List.Lex TranspSymbolLt u v) := by rfl

/-- Generator assignment `a_{h, i} ↦ Equiv.swap h i` on `TranspSym n`. -/
def transpSymToPerm {n : ℕ} (a : TranspSym n) : Equiv.Perm (Fin n) :=
  transpToPerm a.toIndex

/-- Definitional unfolding of `transpSymToPerm`. -/
theorem transpSymToPerm_def {n : ℕ} (a : TranspSym n) :
    transpSymToPerm a = transpToPerm a.toIndex := by rfl

@[simp, grind =]
theorem transpSymToPerm_apply {n : ℕ} (a : TranspSym n) :
    transpSymToPerm a = Equiv.swap a.fst a.snd := by
  rw [transpSymToPerm_def, transpToPerm_apply]
  rfl

@[grind =]
theorem transpSymToPerm_mk {n : ℕ} (e : TranspIndex n) :
    transpSymToPerm (TranspSym.mk e) = transpToPerm e := by rfl

/-- Every transposition generator has order dividing 2:
`(transpSymToPerm a)⁻¹ = transpSymToPerm a`. -/
@[grind =]
theorem transpSymToPerm_inv {n : ℕ} (a : TranspSym n) :
    (transpSymToPerm a)⁻¹ = transpSymToPerm a := by
  simp [transpSymToPerm_apply]

/-- Map a transposition-index word `List (TranspIndex n)` to `List (TranspSym n)`. -/
def toSymWord {n : ℕ} (w : List (TranspIndex n)) : List (TranspSym n) :=
  w.map TranspSym.mk

/-- Definitional unfolding of `toSymWord`. -/
theorem toSymWord_def {n : ℕ} (w : List (TranspIndex n)) :
    toSymWord w = w.map TranspSym.mk := by rfl

@[simp, grind =]
theorem toSymWord_nil {n : ℕ} : toSymWord ([] : List (TranspIndex n)) = [] := by rfl

@[simp, grind =]
theorem toSymWord_cons {n : ℕ} (e : TranspIndex n) (w : List (TranspIndex n)) :
    toSymWord (e :: w) = TranspSym.mk e :: toSymWord w := by rfl

@[simp, grind =]
theorem toSymWord_append {n : ℕ} (u v : List (TranspIndex n)) :
    toSymWord (u ++ v) = toSymWord u ++ toSymWord v := by
  simp [toSymWord_def]

@[simp, grind =]
theorem toSymWord_length {n : ℕ} (w : List (TranspIndex n)) :
    (toSymWord w).length = w.length := by
  simp [toSymWord_def]

/-- `toSymWord` is injective. -/
theorem toSymWord_injective {n : ℕ} : Function.Injective (toSymWord (n := n)) :=
  List.map_injective_iff.mpr (transpIndexEquivSym n).injective

/-- Evaluating `posWord (toSymWord w)` under `transpSymToPerm` agrees with evaluating `posWord w`
under `transpToPerm`. -/
@[grind =]
theorem wordEval_posWord_toSymWord {n : ℕ} (w : List (TranspIndex n)) :
    wordEval transpSymToPerm (posWord (toSymWord w)) = wordEval transpToPerm (posWord w) := by
  rw [wordEval_posWord, wordEval_posWord, toSymWord_def, List.map_map]
  rfl

/-- `WordEquiv` on positive words over `TranspSym n` agrees with `WordEquiv` over
`TranspIndex n`. -/
@[grind =]
theorem wordEquiv_posWord_toSymWord_iff {n : ℕ} {u v : List (TranspIndex n)} :
    WordEquiv transpSymToPerm (posWord (toSymWord u)) (posWord (toSymWord v)) ↔
      WordEquiv transpToPerm (posWord u) (posWord v) := by
  rw [wordEquiv_iff, wordEquiv_iff, wordEval_posWord_toSymWord, wordEval_posWord_toSymWord]

/-- `ShortlexLt` on `posWord (toSymWord u)` and `posWord (toSymWord v)` agrees with
`TranspWordLt u v`. -/
theorem shortlexLt_posWord_toSymWord_iff {n : ℕ} {u v : List (TranspIndex n)} :
    ShortlexLt (posWord (toSymWord u)) (posWord (toSymWord v)) ↔ TranspWordLt u v := by
  rw [shortlexLt_posWord_iff, transpWordLt_iff, toSymWord_length, toSymWord_length]
  suffices h : List.Lex (· < ·) (toSymWord u) (toSymWord v) ↔ List.Lex TranspSymbolLt u v by
    rw [h]
  induction u generalizing v with
  | nil => cases v <;> simp [toSymWord_def]
  | cons a u ih =>
    cases v with
    | nil => simp [toSymWord_def]
    | cons b v =>
      simp only [toSymWord_cons]
      constructor
      · intro hlex
        cases hlex with
        | rel hrel => exact List.Lex.rel (TranspSym.mk_lt_mk_iff.mp hrel)
        | cons hrest => exact List.Lex.cons ((ih (v := v)).mp hrest)
      · intro hlex
        cases hlex with
        | rel hrel => exact List.Lex.rel (TranspSym.mk_lt_mk_iff.mpr hrel)
        | cons hrest => exact List.Lex.cons ((ih (v := v)).mpr hrest)

/-- Replacing every formal inverse `(a, false)` by `(a, true)` in a signed word over `TranspSym n`
preserves group evaluation under `transpSymToPerm`. -/
@[grind =]
theorem wordEval_posWord_map_fst {n : ℕ} (V : List (TranspSym n × Bool)) :
    wordEval transpSymToPerm (posWord (V.map Prod.fst)) = wordEval transpSymToPerm V := by
  induction V with
  | nil => simp
  | cons p V ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp [ih]

/-- If a signed word `V` contains at least one formal inverse `(a, false)`, replacing all letters
by positive letters strictly decreases `V` in `ShortlexLt`. -/
theorem shortlexLt_posWord_map_fst_of_exists_false {n : ℕ} {V : List (TranspSym n × Bool)}
    (h : ∃ p ∈ V, p.2 = false) : ShortlexLt (posWord (V.map Prod.fst)) V := by
  rw [shortlexLt_iff]
  right
  refine ⟨by simp, ?_⟩
  induction V with
  | nil =>
    rcases h with ⟨_, hmem, _⟩
    cases hmem
  | cons p V ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | false =>
      simp only [List.map_cons, posWord_cons]
      exact List.Lex.rel (letterLt_iff.mpr (Or.inr ⟨rfl, rfl, rfl⟩))
    | true =>
      simp only [List.map_cons, posWord_cons]
      apply List.Lex.cons
      apply ih
      rcases h with ⟨q, hqmem, hqf⟩
      rcases List.mem_cons.mp hqmem with rfl | hqV
      · simp at hqf
      · exact ⟨q, hqV, hqf⟩

/-- Every canonical word `W : List (TranspSym n × Bool)` under `transpSymToPerm` consists solely of
positive letters `(a, true)`. -/
theorem forall_snd_true_of_isCanonicalWord {n : ℕ} {W : List (TranspSym n × Bool)}
    (hW : IsCanonicalWord transpSymToPerm W) : ∀ p ∈ W, p.2 = true := by
  rw [isCanonicalWord_def] at hW
  intro p hp
  by_contra hne
  have hfalse : p.2 = false := Bool.eq_false_iff.mpr hne
  have heq : WordEquiv transpSymToPerm W (posWord (W.map Prod.fst)) :=
    (wordEquiv_iff transpSymToPerm).mpr (wordEval_posWord_map_fst W).symm
  exact hW _ heq (shortlexLt_posWord_map_fst_of_exists_false ⟨p, hp, hfalse⟩)

/-- Every canonical word `W : List (TranspSym n × Bool)` under `transpSymToPerm` has the form
`posWord (toSymWord u)` for a transposition-index word `u : List (TranspIndex n)`. -/
theorem exists_posWord_toSymWord_of_isCanonicalWord {n : ℕ} {W : List (TranspSym n × Bool)}
    (hW : IsCanonicalWord transpSymToPerm W) :
    ∃ u : List (TranspIndex n), W = posWord (toSymWord u) := by
  have hpos := forall_snd_true_of_isCanonicalWord hW
  refine ⟨W.map (fun p ↦ p.1.toIndex), ?_⟩
  induction W with
  | nil => simp
  | cons p W ih =>
    rcases p with ⟨⟨e⟩, b⟩
    have hb : b = true := hpos _ List.mem_cons_self
    subst hb
    have hrest : ∀ q ∈ W, q.2 = true := fun q hq ↦ hpos q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, toSymWord_cons, posWord_cons]
    have hW' : IsCanonicalWord transpSymToPerm W := by
      rw [isCanonicalWord_def] at hW ⊢
      intro V hWV hlt
      have hlt' := shortlexLt_append_congr [(TranspSym.mk e, true)] [] hlt
      simp only [List.singleton_append, List.append_nil] at hlt'
      exact hW ((TranspSym.mk e, true) :: V)
        ((wordEquiv_iff transpSymToPerm).mpr
          (by simp [(wordEquiv_iff transpSymToPerm).mp hWV])) hlt'
    exact congrArg ((TranspSym.mk e, true) :: ·) (ih hW' hrest)

end TranspositionOrder

section StructuralRemarksAndCanonicalTheorem

/-- If `W` is word-equivalent to a strictly `ShortlexLt`-smaller word `V`, then no word containing
`W` as a contiguous subword `A ++ W ++ B` is canonical. -/
theorem not_isCanonicalWord_of_sublist_shortlexLt {α G : Type*} [Group G] [LinearOrder α]
    {φ : α → G} {W V : List (α × Bool)} (heq : WordEquiv φ W V) (hlt : ShortlexLt V W)
    (A B : List (α × Bool)) : ¬ IsCanonicalWord φ (A ++ W ++ B) := by
  rw [isCanonicalWord_def]
  intro hcan
  have heq' : WordEquiv φ (A ++ W ++ B) (A ++ V ++ B) := by
    rw [wordEquiv_iff] at heq ⊢
    simp [heq]
  exact hcan (A ++ V ++ B) heq' (shortlexLt_append_congr A B hlt)

private lemma swap_mul_swap_case_fst_eq {α : Type*} [DecidableEq α] {h i k : α}
    (hhi : h ≠ i) (hhk : h ≠ k) (hik : i ≠ k) :
    Equiv.swap h k * Equiv.swap h i = Equiv.swap h i * Equiv.swap i k := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_swap_case_snd_eq_fst {α : Type*} [DecidableEq α] {h i k : α}
    (hhi : h ≠ i) (hhk : h ≠ k) (hik : i ≠ k) :
    Equiv.swap i k * Equiv.swap h i = Equiv.swap h i * Equiv.swap h k := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_swap_disjoint {α : Type*} [DecidableEq α] {j k h i : α}
    (hjh : j ≠ h) (hji : j ≠ i) (hkh : k ≠ h) (hki : k ≠ i) :
    Equiv.swap j k * Equiv.swap h i = Equiv.swap h i * Equiv.swap j k := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

private lemma swap_mul_swap_same_right {α : Type*} [DecidableEq α] {i j k : α}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.swap i k * Equiv.swap j k = Equiv.swap i j * Equiv.swap i k := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

/-- Three-case reduction on `TranspIndex n`: for `x = (j, k)` (`j < k`) and `y = (h, i)` (`h < i`)
with `i < k`, the two-letter word `[x, y]` is equivalent to `[y, (i, k)]` if `j = h`, to
`[y, (h, k)]` if `j = i`, and to `[y, x]` otherwise, each strictly `<_w`-smaller than `[x, y]`. -/
theorem exists_transpWordLt_of_snd_gt {n : ℕ} (x y : TranspIndex n) (hik : y.1.2 < x.1.2) :
    let w : List (TranspIndex n) :=
      if _ : x.1.1 = y.1.1 then [y, ⟨(y.1.2, x.1.2), hik⟩]
      else if _ : x.1.1 = y.1.2 then [y, ⟨(y.1.1, x.1.2), lt_trans y.2 hik⟩]
      else [y, x]
    WordEquiv transpToPerm (posWord [x, y]) (posWord w) ∧ TranspWordLt w [x, y] := by
  rcases x with ⟨⟨j, k⟩, hjk⟩
  rcases y with ⟨⟨h, i⟩, hhi⟩
  dsimp only at hik ⊢
  have hhk : h < k := lt_trans hhi hik
  have hlt_sym : TranspSymbolLt ⟨(h, i), hhi⟩ ⟨(j, k), hjk⟩ := Or.inl hik
  split_ifs with hjh hji
  · subst hjh
    refine ⟨?_, Or.inr ⟨rfl, List.Lex.rel hlt_sym⟩⟩
    rw [wordEquiv_iff]
    simp only [posWord_cons, posWord_nil, wordEval_cons, wordEval_nil, mul_one, Bool.cond_true,
      transpToPerm_apply]
    exact swap_mul_swap_case_fst_eq (ne_of_lt hhi) (ne_of_lt hhk) (ne_of_lt hik)
  · subst hji
    refine ⟨?_, Or.inr ⟨rfl, List.Lex.rel hlt_sym⟩⟩
    rw [wordEquiv_iff]
    simp only [posWord_cons, posWord_nil, wordEval_cons, wordEval_nil, mul_one, Bool.cond_true,
      transpToPerm_apply]
    exact swap_mul_swap_case_snd_eq_fst (ne_of_lt hhi) (ne_of_lt hhk) (ne_of_lt hik)
  · refine ⟨?_, Or.inr ⟨rfl, List.Lex.rel hlt_sym⟩⟩
    rw [wordEquiv_iff]
    simp only [posWord_cons, posWord_nil, wordEval_cons, wordEval_nil, mul_one, Bool.cond_true,
      transpToPerm_apply]
    exact swap_mul_swap_disjoint hjh hji (ne_of_gt hhk) (ne_of_gt hik)

/-- For transposition symbols `e₁ = (j, k)` and `e₂ = (h, i)` with `i < k`, the word
`[(e₁, true), (e₂, true)]` is word-equivalent to a strictly `ShortlexLt`-smaller positive
two-letter word. -/
theorem exists_lt_equiv_of_snd_gt {n : ℕ} {e₁ e₂ : TranspSym n} (hgt : e₂.snd < e₁.snd) :
    ∃ c₁ c₂ : TranspSym n,
      WordEquiv transpSymToPerm [(e₁, true), (e₂, true)] [(c₁, true), (c₂, true)] ∧
        ShortlexLt [(c₁, true), (c₂, true)] [(e₁, true), (e₂, true)] := by
  have h := exists_transpWordLt_of_snd_gt e₁.toIndex e₂.toIndex hgt
  dsimp only at h
  rcases h with ⟨heq, hlt⟩
  let w : List (TranspIndex n) :=
    if _ : e₁.toIndex.1.1 = e₂.toIndex.1.1 then
      [e₂.toIndex, ⟨(e₂.toIndex.1.2, e₁.toIndex.1.2), hgt⟩]
    else if _ : e₁.toIndex.1.1 = e₂.toIndex.1.2 then
      [e₂.toIndex, ⟨(e₂.toIndex.1.1, e₁.toIndex.1.2), lt_trans e₂.toIndex.2 hgt⟩]
    else [e₂.toIndex, e₁.toIndex]
  have hwlen : w.length = 2 := by
    dsimp only [w]
    split_ifs <;> rfl
  rcases w_eq : w with _ | ⟨z₁, _ | ⟨z₂, _ | _⟩⟩
  · simp [w_eq] at hwlen
  · simp [w_eq] at hwlen
  · refine ⟨TranspSym.mk z₁, TranspSym.mk z₂, ?_, ?_⟩
    · have heq' : WordEquiv transpSymToPerm
          (posWord (toSymWord [e₁.toIndex, e₂.toIndex]))
          (posWord (toSymWord [z₁, z₂])) :=
        wordEquiv_posWord_toSymWord_iff.mpr (w_eq ▸ heq)
      simp only [toSymWord_cons, toSymWord_nil, posWord_cons, posWord_nil] at heq'
      exact heq'
    · have hlt' : ShortlexLt (posWord (toSymWord [z₁, z₂]))
          (posWord (toSymWord [e₁.toIndex, e₂.toIndex])) :=
        shortlexLt_posWord_toSymWord_iff.mpr (w_eq ▸ hlt)
      simp only [toSymWord_cons, toSymWord_nil, posWord_cons, posWord_nil] at hlt'
      exact hlt'
  · simp [w_eq] at hwlen

/-- For `e₁ = (i, k)` and `e₂ = (j, k)` with `i < j < k`, `[(e₁, true), (e₂, true)]` is equivalent
to `[( (i, j), true ), (e₁, true)]`, which is strictly `ShortlexLt`-smaller. -/
theorem wordEquiv_and_lt_of_fst_lt_of_snd_eq {n : ℕ} {e₁ e₂ : TranspSym n}
    (hsnd : e₁.snd = e₂.snd) (hfst : e₁.fst < e₂.fst) :
    let c : TranspSym n := ⟨(e₁.fst, e₂.fst), hfst⟩
    WordEquiv transpSymToPerm [(e₁, true), (e₂, true)] [(c, true), (e₁, true)] ∧
      ShortlexLt [(c, true), (e₁, true)] [(e₁, true), (e₂, true)] := by
  intro c
  have hjk : e₂.fst < e₁.snd := hsnd ▸ e₂.fst_lt_snd
  refine ⟨?_, ?_⟩
  · rw [wordEquiv_iff]
    simp only [wordEval_cons, wordEval_nil, mul_one, Bool.cond_true, transpSymToPerm_apply, hsnd]
    exact swap_mul_swap_same_right (ne_of_lt hfst) (ne_of_lt (hsnd ▸ e₁.fst_lt_snd))
      (ne_of_lt e₂.fst_lt_snd)
  · rw [shortlexLt_iff]
    refine Or.inr ⟨rfl, List.Lex.rel ?_⟩
    rw [letterLt_true_iff, TranspSym.lt_iff]
    exact Or.inl hjk

/-- For any two transposition symbols `e₁, e₂ : TranspSym n` with equal second coordinate
`e₁.snd = e₂.snd`, the word `[(e₁, true), (e₂, true)]` is word-equivalent to a strictly
`ShortlexLt`-smaller signed word (`[]` of length `0 < 2` when `e₁ = e₂`, and a smaller two-letter
positive word when `e₁.fst ≠ e₂.fst`). -/
theorem exists_lt_equiv_of_snd_eq {n : ℕ} {e₁ e₂ : TranspSym n} (hsnd : e₁.snd = e₂.snd) :
    ∃ V : List (TranspSym n × Bool),
      WordEquiv transpSymToPerm [(e₁, true), (e₂, true)] V ∧
        ShortlexLt V [(e₁, true), (e₂, true)] := by
  rcases lt_trichotomy e₁.fst e₂.fst with hlt | heq | hgt
  · obtain ⟨hw, hsl⟩ := wordEquiv_and_lt_of_fst_lt_of_snd_eq hsnd hlt
    exact ⟨_, hw, hsl⟩
  · have he₁₂ : e₁ = e₂ := TranspSym.ext_coords heq hsnd
    subst he₁₂
    refine ⟨[], ?_, shortlexLt_iff.mpr (Or.inl (by simp))⟩
    rw [wordEquiv_iff]
    simp [transpSymToPerm_apply]
  · let c : TranspSym n := ⟨(e₂.fst, e₁.fst), hgt⟩
    refine ⟨[(c, true), (e₁, true)], ?_, ?_⟩
    · rw [wordEquiv_iff]
      simp only [wordEval_cons, wordEval_nil, mul_one, Bool.cond_true, transpSymToPerm_apply, c,
        TranspSym.fst_mk, TranspSym.snd_mk, hsnd]
      rw [Equiv.swap_comm e₂.fst e₁.fst]
      exact swap_mul_swap_same_right (ne_of_gt hgt) (ne_of_lt (hsnd ▸ e₁.fst_lt_snd))
        (ne_of_lt e₂.fst_lt_snd)
    · rw [shortlexLt_iff]
      refine Or.inr ⟨rfl, List.Lex.rel ?_⟩
      rw [letterLt_true_iff, TranspSym.lt_iff]
      exact Or.inl e₁.fst_lt_snd

/-- If `[(e₁, true), (e₂, true)]` occurs adjacently inside a canonical word under `transpSymToPerm`,
then `e₁.snd < e₂.snd`. -/
theorem snd_lt_of_adjacent_in_canonicalWord {n : ℕ} {e₁ e₂ : TranspSym n}
    {A B : List (TranspSym n × Bool)}
    (hcan : IsCanonicalWord transpSymToPerm (A ++ [(e₁, true), (e₂, true)] ++ B)) :
    e₁.snd < e₂.snd := by
  rcases lt_trichotomy e₁.snd e₂.snd with hlt | heq | hgt
  · exact hlt
  · obtain ⟨V, hw, hsl⟩ := exists_lt_equiv_of_snd_eq heq
    exact False.elim (not_isCanonicalWord_of_sublist_shortlexLt hw hsl A B hcan)
  · obtain ⟨c₁, c₂, hw, hsl⟩ := exists_lt_equiv_of_snd_gt hgt
    exact False.elim (not_isCanonicalWord_of_sublist_shortlexLt hw hsl A B hcan)

private lemma isChain_snd_lt_of_adjacent {n : ℕ} :
    ∀ u : List (TranspIndex n),
      (∀ (x : List (TranspIndex n)) (e₁ e₂ : TranspIndex n) (y : List (TranspIndex n)),
        u = x ++ [e₁, e₂] ++ y → e₁.1.2 < e₂.1.2) →
      List.IsChain (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) u
  | [], _ => .nil
  | [_], _ => .singleton _
  | e₁ :: e₂ :: rest, hadj => by
    rw [List.isChain_cons_cons]
    refine ⟨hadj [] e₁ e₂ rest rfl, isChain_snd_lt_of_adjacent (e₂ :: rest) fun x a b y hxy ↦ ?_⟩
    exact hadj (e₁ :: x) a b y (by simp [hxy])

/-- Every transposition word `u : List (TranspIndex n)` outside `symmCanonicalLanguage n` (`1 ≤ n`)
contains two adjacent transpositions either from the same row (`e₁.1.2 = e₂.1.2`) or with strictly
decreasing second coordinates (`e₂.1.2 < e₁.1.2`). -/
theorem exists_adjacent_snd_eq_or_gt_of_not_mem_symmCanonicalLanguage {n : ℕ} (hn : 1 ≤ n)
    {u : List (TranspIndex n)} (hu : u ∉ symmCanonicalLanguage n) :
    ∃ (x : List (TranspIndex n)) (e₁ e₂ : TranspIndex n) (y : List (TranspIndex n)),
      u = x ++ [e₁, e₂] ++ y ∧ (e₁.1.2 = e₂.1.2 ∨ e₂.1.2 < e₁.1.2) := by
  by_contra hno
  push Not at hno
  apply hu
  rw [mem_symmCanonicalLanguage_iff_isChain hn]
  refine isChain_snd_lt_of_adjacent u fun x e₁ e₂ y hxy ↦ ?_
  obtain ⟨hne, hle⟩ := hno x e₁ e₂ y hxy
  exact lt_of_le_of_ne hle hne

/-- For `1 ≤ n`, if `posWord (toSymWord u)` is canonical under `transpSymToPerm`, then
`u ∈ symmCanonicalLanguage n`. -/
theorem mem_symmCanonicalLanguage_of_isCanonicalWord {n : ℕ} (hn : 1 ≤ n)
    {u : List (TranspIndex n)} (hcan : IsCanonicalWord transpSymToPerm (posWord (toSymWord u))) :
    u ∈ symmCanonicalLanguage n := by
  rw [mem_symmCanonicalLanguage_iff_isChain hn]
  refine isChain_snd_lt_of_adjacent u fun x e₁ e₂ y hxy ↦ ?_
  have hsplit : posWord (toSymWord u) =
      posWord (toSymWord x) ++ [(TranspSym.mk e₁, true), (TranspSym.mk e₂, true)] ++
        posWord (toSymWord y) := by
    simp [hxy, toSymWord_def, posWord_def]
  exact snd_lt_of_adjacent_in_canonicalWord (hsplit ▸ hcan)

/-- Every word `a ∈ symmCanonicalLanguage n` maps to a canonical word `posWord (toSymWord a)` under
`transpSymToPerm` and `ShortlexLt`. -/
theorem isCanonicalWord_of_mem_symmCanonicalLanguage {n : ℕ} {a : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n) :
    IsCanonicalWord transpSymToPerm (posWord (toSymWord a)) := by
  have hn : 1 ≤ n := (mem_symmCanonicalLanguage_iff_of_any.mp ha).1
  obtain ⟨W, heq, hWcan⟩ := exists_canonicalWord transpSymToPerm (posWord (toSymWord a))
  obtain ⟨b, rfl⟩ := exists_posWord_toSymWord_of_isCanonicalWord hWcan
  have hb : b ∈ symmCanonicalLanguage n := mem_symmCanonicalLanguage_of_isCanonicalWord hn hWcan
  have heval : wordEval transpToPerm (posWord a) = wordEval transpToPerm (posWord b) :=
    (wordEquiv_iff transpToPerm).mp (wordEquiv_posWord_toSymWord_iff.mp heq)
  have hab : a = b := wordEval_posWord_injOn_symmCanonicalLanguage n ha hb heval
  exact hab ▸ hWcan

/-- For every `a ∈ symmCanonicalLanguage n` and every distinct equivalent signed word `V`,
`ShortlexLt (posWord (toSymWord a)) V`. -/
theorem shortlexLt_of_mem_symmCanonicalLanguage {n : ℕ} {a : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n) {V : List (TranspSym n × Bool)}
    (heq : WordEquiv transpSymToPerm (posWord (toSymWord a)) V)
    (hne : V ≠ posWord (toSymWord a)) :
    ShortlexLt (posWord (toSymWord a)) V :=
  (isCanonicalWord_iff_lt transpSymToPerm _).mp
    (isCanonicalWord_of_mem_symmCanonicalLanguage ha) V heq hne

/-- Positive-word canonical-order theorem: for every `a ∈ symmCanonicalLanguage n` and every
distinct transposition word `b : List (TranspIndex n)` with `a ~ b`, we have `a <_w b`. -/
theorem transpWordLt_of_mem_symmCanonicalLanguage {n : ℕ} {a b : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n)
    (heq : WordEquiv transpToPerm (posWord a) (posWord b)) (hne : b ≠ a) :
    TranspWordLt a b := by
  rw [← shortlexLt_posWord_toSymWord_iff]
  refine shortlexLt_of_mem_symmCanonicalLanguage ha
    (wordEquiv_posWord_toSymWord_iff.mpr heq) fun hpos ↦ hne ?_
  exact toSymWord_injective (posWord_injective hpos)

/-- For `1 ≤ n`, a transposition word `a : List (TranspIndex n)` belongs to
`symmCanonicalLanguage n` if and only if `posWord (toSymWord a)` is canonical under
`transpSymToPerm`. -/
theorem symmCanonicalLanguage_iff_isCanonicalWord {n : ℕ} (hn : 1 ≤ n)
    {a : List (TranspIndex n)} :
    a ∈ symmCanonicalLanguage n ↔ IsCanonicalWord transpSymToPerm (posWord (toSymWord a)) :=
  ⟨isCanonicalWord_of_mem_symmCanonicalLanguage, mem_symmCanonicalLanguage_of_isCanonicalWord hn⟩

/-- For `1 ≤ n`, the canonical words `List (TranspSym n × Bool)` of `S_n` under `transpSymToPerm`
and `ShortlexLt` are precisely the images `posWord (toSymWord a)` of words
`a ∈ symmCanonicalLanguage n`. -/
theorem isCanonicalWord_iff_mem_image_symmCanonicalLanguage {n : ℕ} (hn : 1 ≤ n)
    {W : List (TranspSym n × Bool)} :
    IsCanonicalWord transpSymToPerm W ↔
      W ∈ (fun a ↦ posWord (toSymWord a)) ''
        (symmCanonicalLanguage n : Set (List (TranspIndex n))) := by
  refine ⟨fun hW ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := exists_posWord_toSymWord_of_isCanonicalWord hW
    exact ⟨u, mem_symmCanonicalLanguage_of_isCanonicalWord hn hW, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact isCanonicalWord_of_mem_symmCanonicalLanguage ha

end StructuralRemarksAndCanonicalTheorem

section MinimumLengthCorollary

/-- Every accepted word `a ∈ symmCanonicalLanguage n` has minimum length among all equivalent
signed words over `TranspSym n`. -/
theorem canonical_length_le_of_wordEquiv_sym {n : ℕ} {a : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n) {V : List (TranspSym n × Bool)}
    (heq : WordEquiv transpSymToPerm (posWord (toSymWord a)) V) :
    a.length ≤ V.length := by
  by_cases hne : V = posWord (toSymWord a)
  · simp [hne]
  · have hlt := shortlexLt_of_mem_symmCanonicalLanguage ha heq hne
    rcases shortlexLt_iff.mp hlt with hlen | ⟨hlen, _⟩
    · simp only [posWord_length, toSymWord_length] at hlen
      exact le_of_lt hlen
    · simp only [posWord_length, toSymWord_length] at hlen
      exact le_of_eq hlen

private lemma wordEval_map_symMk {n : ℕ} (V : List (TranspIndex n × Bool)) :
    wordEval transpSymToPerm (V.map (Prod.map TranspSym.mk id)) = wordEval transpToPerm V := by
  induction V with
  | nil => simp
  | cons p V ih =>
    rcases p with ⟨e, b⟩
    cases b <;> simp [ih]

/-- Every accepted word `a ∈ symmCanonicalLanguage n` has the minimum length in its equivalence
class of signed transposition words `List (TranspIndex n × Bool)`. -/
theorem canonical_length_le_of_wordEquiv {n : ℕ} {a : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n) {V : List (TranspIndex n × Bool)}
    (heq : WordEquiv transpToPerm (posWord a) V) :
    a.length ≤ V.length := by
  let V' : List (TranspSym n × Bool) := V.map (Prod.map TranspSym.mk id)
  have heq' : WordEquiv transpSymToPerm (posWord (toSymWord a)) V' := by
    rw [wordEquiv_iff, wordEval_posWord_toSymWord, wordEval_map_symMk]
    exact (wordEquiv_iff transpToPerm).mp heq
  have hle := canonical_length_le_of_wordEquiv_sym ha heq'
  simpa [V'] using hle

private lemma exists_transpWord_of_forall_isSwap {n : ℕ} :
    ∀ {l : List (Equiv.Perm (Fin n))}, (∀ g ∈ l, g.IsSwap) →
      ∃ b : List (TranspIndex n), b.length = l.length ∧ wordEval transpToPerm (posWord b) = l.prod
  | [], _ => ⟨[], rfl, by simp⟩
  | g :: l, hl => by
    obtain ⟨x, y, hxy, rfl⟩ := hl g List.mem_cons_self
    obtain ⟨b, hlen, hprod⟩ :=
      exists_transpWord_of_forall_isSwap (fun h hh ↦ hl h (List.mem_cons_of_mem _ hh))
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · refine ⟨⟨(x, y), hlt⟩ :: b, by simp [hlen], ?_⟩
      rw [wordEval_posWord] at hprod ⊢
      simp [hprod]
    · refine ⟨⟨(y, x), hgt⟩ :: b, by simp [hlen], ?_⟩
      rw [wordEval_posWord] at hprod ⊢
      simp [hprod, Equiv.swap_comm]

/-- Intrinsic group-theoretic minimum-length bound: if `a ∈ symmCanonicalLanguage n` and a list `l`
of transpositions in `Equiv.Perm (Fin n)` has product `wordEval transpToPerm (posWord a)`, then
`a.length ≤ l.length`. -/
theorem canonical_length_le_of_isSwap_prod {n : ℕ} {a : List (TranspIndex n)}
    (ha : a ∈ symmCanonicalLanguage n) {l : List (Equiv.Perm (Fin n))}
    (hl : ∀ g ∈ l, g.IsSwap) (hprod : l.prod = wordEval transpToPerm (posWord a)) :
    a.length ≤ l.length := by
  obtain ⟨b, hblen, hbprod⟩ := exists_transpWord_of_forall_isSwap hl
  rw [← hblen, ← posWord_length b]
  exact canonical_length_le_of_wordEquiv ha
    ((wordEquiv_iff transpToPerm).mpr (hprod.symm.trans hbprod.symm))

end MinimumLengthCorollary

section ExpectedMinimumLength

/-- Minimum number of transpositions in a decomposition of `σ : Equiv.Perm (Fin n)` into swaps. -/
noncomputable def minSwapLength {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ l : List (Equiv.Perm (Fin n)), (∀ g ∈ l, g.IsSwap) ∧ l.prod = σ ∧ l.length = k}

/-- Definitional unfolding of `minSwapLength`. -/
theorem minSwapLength_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    minSwapLength σ =
      sInf {k : ℕ |
        ∃ l : List (Equiv.Perm (Fin n)), (∀ g ∈ l, g.IsSwap) ∧ l.prod = σ ∧ l.length = k} := by
  rfl

/-- Every permutation `σ : Equiv.Perm (Fin n)` admits at least one decomposition into swaps. -/
theorem swapLengthSet_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    {k : ℕ |
      ∃ l : List (Equiv.Perm (Fin n)),
        (∀ g ∈ l, g.IsSwap) ∧ l.prod = σ ∧ l.length = k}.Nonempty := by
  obtain ⟨l, hprod, hswap⟩ := σ.swapFactors
  exact ⟨l.length, l, hswap, hprod, rfl⟩

/-- `minSwapLength σ` is attained by an explicit swap factorization of `σ`. -/
theorem exists_isSwap_prod_length_eq_minSwapLength {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ l : List (Equiv.Perm (Fin n)),
      (∀ g ∈ l, g.IsSwap) ∧ l.prod = σ ∧ l.length = minSwapLength σ :=
  Nat.sInf_mem (swapLengthSet_nonempty σ)

/-- Every swap factorization `l` of `σ` has length at least `minSwapLength σ`. -/
theorem minSwapLength_le_of_isSwap_prod {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {l : List (Equiv.Perm (Fin n))} (hl : ∀ g ∈ l, g.IsSwap) (hprod : l.prod = σ) :
    minSwapLength σ ≤ l.length :=
  Nat.sInf_le ⟨l, hl, hprod, rfl⟩

/-- The identity permutation has minimum swap length `0`. -/
@[simp, grind =]
theorem minSwapLength_one (n : ℕ) : minSwapLength (1 : Equiv.Perm (Fin n)) = 0 :=
  Nat.eq_zero_of_le_zero (minSwapLength_le_of_isSwap_prod (l := []) (by simp) List.prod_nil)

private lemma isSwap_transpToPerm {n : ℕ} (e : TranspIndex n) : (transpToPerm e).IsSwap :=
  ⟨e.1.1, e.1.2, ne_of_lt e.2, transpToPerm_apply e⟩

/-- Every canonical transposition word `w ∈ symmCanonicalLanguage n` achieves the exact minimum
swap decomposition length of its permutation `wordEval transpToPerm (posWord w)`. -/
theorem minSwapLength_eq_canonicalLength {n : ℕ} {w : List (TranspIndex n)}
    (hw : w ∈ symmCanonicalLanguage n) :
    minSwapLength (wordEval transpToPerm (posWord w)) = w.length := by
  apply le_antisymm
  · have hle := minSwapLength_le_of_isSwap_prod (l := w.map transpToPerm)
      (fun g hg ↦ by
        obtain ⟨e, _, rfl⟩ := List.mem_map.mp hg
        exact isSwap_transpToPerm e)
      (wordEval_posWord transpToPerm w).symm
    simpa using hle
  · obtain ⟨l, hl, hprod, hlen⟩ :=
      exists_isSwap_prod_length_eq_minSwapLength (wordEval transpToPerm (posWord w))
    rw [← hlen]
    exact canonical_length_le_of_isSwap_prod hw hl hprod

/-- For `1 ≤ n`, `minSwapLength σ` equals the length of the unique canonical word in
`symmCanonicalLanguage n` representing `σ`. -/
theorem minSwapLength_eq_symmCanonicalWord_length {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    minSwapLength σ = ((symmCanonicalWordEquivPerm hn).symm σ).1.length := by
  set w := (symmCanonicalWordEquivPerm hn).symm σ
  have hσ : wordEval transpToPerm (posWord w.1) = σ := by
    rw [← symmCanonicalWordEquivPerm_apply hn w]
    exact (symmCanonicalWordEquivPerm hn).apply_symm_apply σ
  rw [← hσ, minSwapLength_eq_canonicalLength w.2]

private def symmCanonicalWordSuccFun {m : ℕ} (hm : 1 ≤ m) :
    {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m} ⊕
      (Fin m × {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m}) →
      {w : List (TranspIndex (m + 1)) // w ∈ symmCanonicalLanguage (m + 1)}
  | Sum.inl u =>
    ⟨u.1.map liftTranspIndex, (map_liftTranspIndex_mem_symmCanonicalLanguage_iff hm).mpr u.2⟩
  | Sum.inr (i, u) =>
    ⟨u.1.map liftTranspIndex ++ [lastTranspIndex i],
      (map_liftTranspIndex_append_last_mem_iff hm i).mpr u.2⟩

private noncomputable def symmCanonicalWordSuccEquiv {m : ℕ} (hm : 1 ≤ m) :
    {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m} ⊕
      (Fin m × {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m}) ≃
      {w : List (TranspIndex (m + 1)) // w ∈ symmCanonicalLanguage (m + 1)} :=
  Equiv.ofBijective (symmCanonicalWordSuccFun hm)
    ⟨by
      rintro (u₁ | ⟨i₁, u₁⟩) (u₂ | ⟨i₂, u₂⟩) h
      · have hval := Subtype.ext_iff.mp h
        exact congrArg Sum.inl
          (Subtype.ext (List.map_injective_iff.mpr liftTranspIndex_injective hval))
      · have hval : u₁.1.map liftTranspIndex =
            u₂.1.map liftTranspIndex ++ [lastTranspIndex i₂] := Subtype.ext_iff.mp h
        have hmem : lastTranspIndex i₂ ∈ u₁.1.map liftTranspIndex := by
          rw [hval]
          simp
        obtain ⟨e, _, he⟩ := List.mem_map.mp hmem
        exact False.elim (Fin.castSucc_ne_last e.1.2 (by simpa using congrArg (·.1.2) he))
      · have hval : u₁.1.map liftTranspIndex ++ [lastTranspIndex i₁] =
            u₂.1.map liftTranspIndex := Subtype.ext_iff.mp h
        have hmem : lastTranspIndex i₁ ∈ u₂.1.map liftTranspIndex := by
          rw [← hval]
          simp
        obtain ⟨e, _, he⟩ := List.mem_map.mp hmem
        exact False.elim (Fin.castSucc_ne_last e.1.2 (by simpa using congrArg (·.1.2) he))
      · have hval : u₁.1.map liftTranspIndex ++ [lastTranspIndex i₁] =
            u₂.1.map liftTranspIndex ++ [lastTranspIndex i₂] := Subtype.ext_iff.mp h
        obtain ⟨hmap, hlast⟩ := List.append_inj' hval rfl
        have hu : u₁ = u₂ :=
          Subtype.ext (List.map_injective_iff.mpr liftTranspIndex_injective hmap)
        have hi : i₁ = i₂ := lastTranspIndex_injective (List.singleton_inj.mp hlast)
        exact congrArg Sum.inr (Prod.ext hi hu),
     fun ⟨w, hw⟩ ↦ by
      rcases (mem_symmCanonicalLanguage_succ_iff hm).mp hw with ⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩
      · exact ⟨Sum.inl ⟨u, hu⟩, rfl⟩
      · exact ⟨Sum.inr (i, ⟨u, hu⟩), rfl⟩⟩

/-- Inductive recurrence for the total length of all canonical words in `symmCanonicalLanguage`:
for `1 ≤ m`, `S(m + 1) = (m + 1) · S(m) + m · m!`. -/
theorem sum_canonicalWord_length_succ {m : ℕ} (hm : 1 ≤ m) :
    (∑ w : {w : List (TranspIndex (m + 1)) // w ∈ symmCanonicalLanguage (m + 1)},
        (w.1.length : ℝ)) =
      (m + 1 : ℝ) *
        (∑ u : {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m}, (u.1.length : ℝ)) +
        (m : ℝ) * (m.factorial : ℝ) := by
  let W := {u : List (TranspIndex m) // u ∈ symmCanonicalLanguage m}
  rw [← Fintype.sum_equiv (symmCanonicalWordSuccEquiv hm)
    (fun x ↦ (((symmCanonicalWordSuccEquiv hm) x).1.length : ℝ))
    (fun w ↦ (w.1.length : ℝ)) (fun _ ↦ rfl)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hinl : ∀ u : W, (((symmCanonicalWordSuccEquiv hm) (Sum.inl u)).1.length : ℝ) =
      (u.1.length : ℝ) := fun u ↦ by
    change ((symmCanonicalWordSuccFun hm (Sum.inl u)).1.length : ℝ) = _
    simp [symmCanonicalWordSuccFun]
  have hinr : ∀ (i : Fin m) (u : W),
      (((symmCanonicalWordSuccEquiv hm) (Sum.inr (i, u))).1.length : ℝ) =
      (u.1.length : ℝ) + 1 := fun i u ↦ by
    change ((symmCanonicalWordSuccFun hm (Sum.inr (i, u))).1.length : ℝ) = _
    simp [symmCanonicalWordSuccFun]
  simp only [hinl, hinr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    card_symmCanonicalWord hm, nsmul_eq_mul, mul_one, Fintype.card_fin]
  ring

/-- For `1 ≤ n`, the average length of the `n!` canonical transposition words in
`symmCanonicalLanguage n` equals `n - H_n`. -/
theorem expected_canonicalWord_length {n : ℕ} (hn : 1 ≤ n) :
    (∑ w : {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}, (w.1.length : ℝ)) /
        (n.factorial : ℝ) =
      (n : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · have ihk := ih hk
      rw [sum_canonicalWord_length_succ hk, Nat.factorial_succ, harmonic_succ]
      push_cast
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      calc
        (((k : ℝ) + 1) *
              (∑ u : {u : List (TranspIndex k) // u ∈ symmCanonicalLanguage k},
                (u.1.length : ℝ)) +
            (k : ℝ) * (k.factorial : ℝ)) /
            (((k : ℝ) + 1) * (k.factorial : ℝ))
          = (∑ u : {u : List (TranspIndex k) // u ∈ symmCanonicalLanguage k},
                (u.1.length : ℝ)) / (k.factorial : ℝ) +
              (k : ℝ) / ((k : ℝ) + 1) := by
            field_simp
        _ = ((k : ℝ) - (harmonic k : ℝ)) + (k : ℝ) / ((k : ℝ) + 1) := by rw [ihk]
        _ = (k : ℝ) + 1 - ((harmonic k : ℝ) + ((k : ℝ) + 1)⁻¹) := by
            field_simp
            ring
    · have hk0 : k = 0 := by omega
      subst hk0
      have hlen0 : ∀ w : {w : List (TranspIndex 1) // w ∈ symmCanonicalLanguage 1},
          w.1.length = 0 := fun w ↦
        Nat.eq_zero_of_le_zero (length_le_of_mem_symmCanonicalLanguage w.2)
      simp [hlen0, harmonic_succ, harmonic_zero]

/-- The expected minimum number of transpositions in a swap decomposition of a uniform random
permutation `σ : Equiv.Perm (Fin n)` equals `n - H_n`, where `H_n` is the `n`th harmonic number. -/
theorem expected_minSwapLength (n : ℕ) :
    (∑ σ : Equiv.Perm (Fin n), (minSwapLength σ : ℝ)) / (n.factorial : ℝ) =
      (n : ℝ) - (harmonic n : ℝ) := by
  cases n with
  | zero =>
    have h1 : ∀ σ : Equiv.Perm (Fin 0), minSwapLength σ = 0 := fun σ ↦ by
      rw [Subsingleton.elim σ 1, minSwapLength_one]
    simp [h1, harmonic_zero]
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [← Fintype.sum_equiv (symmCanonicalWordEquivPerm hn)
      (fun w ↦ (w.1.length : ℝ))
      (fun σ ↦ (minSwapLength σ : ℝ))
      (fun w ↦ by
        simp only [symmCanonicalWordEquivPerm_apply, minSwapLength_eq_canonicalLength w.2])]
    exact expected_canonicalWord_length hn

end ExpectedMinimumLength

end Papers.arxiv_2311_16347
