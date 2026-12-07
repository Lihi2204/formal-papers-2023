module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Anatoly Zavyalov,
   "Transduction of Automatic Sequences and Applications", arXiv:2303.15203 (v2),
   https://arxiv.org/abs/2303.15203v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import PaperLib.Combinatorics.Words.OverlapFree
public import PaperLib.Computability.AutomaticSequence.Transducer
public import PaperLib.Computability.AutomaticSequence.ThueMorse
public import TauCeti.Computability.DFAO

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Computability.AutomaticSequence.ReadingDirection
import TauCeti.Data.Nat.Digits

/-!
# Overlap-Free Dyck Words

Formalization of the overlap-free Dyck word construction from Shallit and Zavyalov
(`arXiv:2303.15203v2`, Section 5.2), proving under standard Lean axioms that the explicit binary
sequence `ySeq n = 00 x_n 11` built via `TauCeti.thueMorseMorphism` consists of overlap-free
Dyck words of exact nesting level `3` for all `n ≥ 1`.

## Formalization Notes

Under literal prose (`1` as left parenthesis `U`, `0` as right parenthesis `D`), `ySeq n` begins
with `00` (`[D, D]`) and is never a Dyck word; the transducer and construction `y_n = 00 x_n 11`
use `0 ↦ U`, `1 ↦ D`.
-/

@[expose] public section

namespace DyckWord

/-- Prefix height of a `DyckWord` after `k` steps: excess of `U` over `D` in the first `k` steps. -/
def height (d : DyckWord) (k : ℕ) : ℕ :=
  (d.toList.take k).count DyckStep.U - (d.toList.take k).count DyckStep.D

/-- Definitional unfolding of `DyckWord.height`. -/
theorem height_def (d : DyckWord) (k : ℕ) :
    d.height k = (d.toList.take k).count DyckStep.U - (d.toList.take k).count DyckStep.D := rfl

/-- Predicate asserting that every prefix of `d` has height at most `N`. -/
def HeightBounded (d : DyckWord) (N : ℕ) : Prop := ∀ k : ℕ, d.height k ≤ N

@[simp] private theorem heightBounded_zero (N : ℕ) : (0 : DyckWord).HeightBounded N :=
  fun _ ↦ by simp [height, DyckWord.toList_eq_nil.mpr rfl]

@[simp] private theorem heightBounded_nest_zero (d : DyckWord) : ¬ d.nest.HeightBounded 0 := by
  intro h; have h1 := h 1; simp [height, DyckWord.nest] at h1

private theorem heightBounded_iff_le_length {d : DyckWord} {N : ℕ} :
    d.HeightBounded N ↔ ∀ k ≤ d.toList.length, d.height k ≤ N := by
  refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  by_cases hk : k ≤ d.toList.length
  · exact h k hk
  · have hge : d.toList.length ≤ k := Nat.le_of_not_le hk
    have heq : d.height k = d.height d.toList.length := by
      simp [height, List.take_of_length_le hge]
    rw [heq]; exact h d.toList.length le_rfl

private theorem height_add_of_le (d₁ d₂ : DyckWord) {k : ℕ} (hk : k ≤ d₁.toList.length) :
    (d₁ + d₂).height k = d₁.height k := by
  change ((d₁.toList ++ d₂.toList).take k).count DyckStep.U -
      ((d₁.toList ++ d₂.toList).take k).count DyckStep.D = _
  rw [List.take_append_of_le_length hk]; rfl

private theorem height_add_of_ge (d₁ d₂ : DyckWord) {k : ℕ} (hk : d₁.toList.length ≤ k) :
    (d₁ + d₂).height k = d₂.height (k - d₁.toList.length) := by
  change ((d₁.toList ++ d₂.toList).take k).count DyckStep.U -
      ((d₁.toList ++ d₂.toList).take k).count DyckStep.D = _
  rw [List.take_append, List.take_of_length_le hk, List.count_append, List.count_append,
    d₁.count_U_eq_count_D, Nat.add_sub_add_left]; rfl

private theorem heightBounded_add_iff {d₁ d₂ : DyckWord} {N : ℕ} :
    (d₁ + d₂).HeightBounded N ↔ d₁.HeightBounded N ∧ d₂.HeightBounded N := by
  constructor
  · intro h
    refine ⟨heightBounded_iff_le_length.mpr fun k hk ↦ ?_, fun k ↦ ?_⟩
    · rw [← height_add_of_le d₁ d₂ hk]; exact h k
    · have := h (d₁.toList.length + k)
      rw [height_add_of_ge d₁ d₂ (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at this
      exact this
  · rintro ⟨h₁, h₂⟩ k
    by_cases hk : k ≤ d₁.toList.length
    · rw [height_add_of_le d₁ d₂ hk]; exact h₁ k
    · rw [height_add_of_ge d₁ d₂ (Nat.le_of_not_le hk)]; exact h₂ _

private theorem height_nest_succ (d : DyckWord) {j : ℕ} (hj : j ≤ d.toList.length) :
    d.nest.height (j + 1) = d.height j + 1 := by
  have htake : d.nest.toList.take (j + 1) = DyckStep.U :: d.toList.take j := by
    change ([DyckStep.U] ++ d.toList ++ [DyckStep.D]).take (j + 1) = _
    rw [List.append_assoc, List.singleton_append, List.take_succ_cons,
      List.take_append_of_le_length hj]
  rw [height_def, htake, List.count_cons_self, List.count_cons_of_ne (by decide)]
  have hle := d.count_D_le_count_U j
  rw [height_def]; omega

private theorem heightBounded_nest_iff {d : DyckWord} {N : ℕ} :
    d.nest.HeightBounded (N + 1) ↔ d.HeightBounded N := by
  constructor
  · intro h
    refine heightBounded_iff_le_length.mpr fun j hj ↦ ?_
    have h1 := h (j + 1)
    rw [height_nest_succ d hj] at h1; omega
  · intro h k
    cases k with
    | zero => simp [height]
    | succ j =>
      by_cases hj : j ≤ d.toList.length
      · rw [height_nest_succ d hj]; exact Nat.add_le_add_right (h j) 1
      · have hge : d.nest.toList.length ≤ j + 1 := by
          change ([DyckStep.U] ++ d.toList ++ [DyckStep.D]).length ≤ j + 1
          simp; omega
        rw [height_def, List.take_of_length_le hge, d.nest.count_U_eq_count_D, Nat.sub_self]
        exact Nat.zero_le _

end DyckWord

namespace Papers.arxiv_2303_15203

open List PaperLib

/-! ### 1. Thue–Morse helpers, `xSeq`/`ySeq`, literal erratum, and Dyck nesting level -/

/-- Word expansion of `TauCeti.thueMorseMorphism` on `List Bool`. -/
def muWord (w : List Bool) : List Bool := TauCeti.thueMorseMorphism.expandWord w
theorem muWord_def (w : List Bool) : muWord w = TauCeti.thueMorseMorphism.expandWord w := rfl
@[simp] theorem muWord_nil : muWord [] = [] := TauCeti.UniformMorphism.expandWord_nil _
@[simp] theorem muWord_append (u v : List Bool) :
    muWord (u ++ v) = muWord u ++ muWord v := TauCeti.UniformMorphism.expandWord_append _ u v
@[simp] theorem length_muWord (w : List Bool) : (muWord w).length = 2 * w.length :=
  TauCeti.thueMorseMorphism.length_expandWord w
theorem muWord_singleton (b : Bool) : muWord [b] = [b, !b] := by
  rw [muWord_def, TauCeti.UniformMorphism.expandWord_singleton,
    TauCeti.UniformMorphism.wordBlock_def, show List.finRange 2 = [0, 1] from rfl]
  simp [TauCeti.thueMorseMorphism_block_zero, TauCeti.thueMorseMorphism_block_one]
@[simp] theorem muWord_cons (b : Bool) (w : List Bool) :
    muWord (b :: w) = b :: (!b) :: muWord w := by
  rw [← List.singleton_append, muWord_append, muWord_singleton]; rfl
private theorem length_muWord_sq (w : List Bool) : (muWord^[2] w).length = 4 * w.length := by
  rw [Function.iterate_succ_apply', Function.iterate_one, length_muWord, length_muWord]; ring
private theorem getElem?_muWord_even (w : List Bool) (j : ℕ) : (muWord w)[2 * j]? = w[j]? := by
  induction w generalizing j with
  | nil => simp
  | cons b w ih => cases j with
    | zero => simp
    | succ j => simpa [Nat.mul_succ] using ih j
private theorem getElem?_muWord_odd (w : List Bool) (j : ℕ) :
    (muWord w)[2 * j + 1]? = w[j]?.map (!·) := by
  induction w generalizing j with
  | nil => simp
  | cons b w ih => cases j with
    | zero => simp
    | succ j => simpa [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega] using ih j
private theorem bitCompl_muWord (w : List Bool) :
    List.bitCompl (muWord w) = muWord (List.bitCompl w) := by
  induction w with
  | nil => simp [List.bitCompl_def]
  | cons b w ih => simp only [muWord_cons, List.bitCompl_cons, Bool.not_not, ih]
private theorem reverse_muWord (w : List Bool) :
    (muWord w).reverse = muWord (List.bitCompl w.reverse) := by
  induction w with
  | nil => simp [List.bitCompl_def]
  | cons b w ih =>
    simp only [muWord_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append, ih, List.bitCompl_def, List.map_append, List.map_singleton]
    rw [← List.bitCompl_def, muWord_append, muWord_singleton]; simp

/-- Auxiliary word sequence `x_0 = 10` and `x_{n+1} = μ(101 · μ(x_n) · 101)`. -/
def xSeq : ℕ → List Bool
  | 0 => [true, false]
  | n + 1 => muWord ([true, false, true] ++ muWord (xSeq n) ++ [true, false, true])
@[simp] theorem xSeq_zero : xSeq 0 = [true, false] := rfl
theorem xSeq_succ (n : ℕ) :
    xSeq (n + 1) = muWord ([true, false, true] ++ muWord (xSeq n) ++ [true, false, true]) := rfl
/-- Explicit binary sequence `y_n = 00 · x_n · 11`. -/
def ySeq (n : ℕ) : List Bool := [false, false] ++ xSeq n ++ [true, true]
theorem ySeq_def (n : ℕ) : ySeq n = [false, false] ++ xSeq n ++ [true, true] := rfl
@[simp] theorem ySeq_zero : ySeq 0 = [false, false, true, false, true, true] := rfl

/-- Literal Dyck-step map assigning `1 ↦ U` and `0 ↦ D`. -/
def toDyckStepLiteral (b : Bool) : DyckStep := if b then DyckStep.U else DyckStep.D
/-- Literal Dyck-step list map (`1 ↦ U`, `0 ↦ D`). -/
def toDyckStepsLiteral (w : List Bool) : List DyckStep := w.map toDyckStepLiteral
/-- General counterexample showing no `ySeq n` is a `DyckWord` under `1 ↦ U`, `0 ↦ D`. -/
theorem erratum_L595_ySeq_not_dyck (n : ℕ) :
    ¬ ∃ d : DyckWord, d.toList = toDyckStepsLiteral (ySeq n) := by
  rintro ⟨d, hd⟩; have h1 := d.count_D_le_count_U 1; rw [hd] at h1
  simp [ySeq_def, toDyckStepsLiteral, toDyckStepLiteral] at h1
/-- Concrete counterexample showing `ySeq 0` is not a `DyckWord` under `1 ↦ U`, `0 ↦ D`. -/
theorem erratum_L595_y0_not_dyck :
    ¬ ∃ d : DyckWord, d.toList = toDyckStepsLiteral (ySeq 0) := erratum_L595_ySeq_not_dyck 0

/-- Repaired Dyck-step map (`false ↦ DyckStep.U`, `true ↦ DyckStep.D`). -/
def toDyckStep (b : Bool) : DyckStep := if b then DyckStep.D else DyckStep.U
@[simp] theorem toDyckStep_false : toDyckStep false = DyckStep.U := rfl
@[simp] theorem toDyckStep_true : toDyckStep true = DyckStep.D := rfl
/-- Conversion from binary lists to `DyckStep` lists under `0 ↦ U`, `1 ↦ D`. -/
def toDyckSteps (w : List Bool) : List DyckStep := w.map toDyckStep
theorem toDyckSteps_def (w : List Bool) : toDyckSteps w = w.map toDyckStep := rfl
@[simp] theorem length_toDyckSteps (w : List Bool) : (toDyckSteps w).length = w.length :=
  List.length_map _
@[simp] theorem count_U_toDyckSteps (w : List Bool) :
    (toDyckSteps w).count DyckStep.U = w.count false := by
  rw [toDyckSteps_def]; induction w with | nil => rfl | cons b w ih => cases b <;> simp [ih]
@[simp] theorem count_D_toDyckSteps (w : List Bool) :
    (toDyckSteps w).count DyckStep.D = w.count true := by
  rw [toDyckSteps_def]; induction w with | nil => rfl | cons b w ih => cases b <;> simp [ih]

/-- Predicate asserting a binary list represents a balanced Dyck word under `0 ↦ U`, `1 ↦ D`. -/
def IsValidDyckBits (w : List Bool) : Prop := ∃ d : DyckWord, d.toList = toDyckSteps w
/-- Characterization of `IsValidDyckBits` by bit counts and prefix dominance. -/
theorem isValidDyckBits_iff_counts (w : List Bool) :
    IsValidDyckBits w ↔
      w.count false = w.count true ∧ ∀ i : ℕ, (w.take i).count true ≤ (w.take i).count false := by
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨by simpa [hd] using d.count_U_eq_count_D, fun i ↦ ?_⟩,
    fun ⟨heq, hp⟩ ↦ ⟨⟨toDyckSteps w, by simp [heq], fun i ↦ ?_⟩, rfl⟩⟩
  · have hi := d.count_D_le_count_U i; rw [hd, toDyckSteps_def, ← List.map_take] at hi
    simpa only [← toDyckSteps_def, count_D_toDyckSteps, count_U_toDyckSteps] using hi
  · rw [toDyckSteps_def, ← List.map_take]
    simpa only [← toDyckSteps_def, count_D_toDyckSteps, count_U_toDyckSteps] using hp i

/-- Recursive nesting level of a `DyckWord`: `N(ε) = 0`, `N(U x D) = N(x) + 1`, and
`N(x y) = max (N x) (N y)`. -/
def nestingLevel (d : DyckWord) : ℕ :=
  if h : d = 0 then 0 else max (nestingLevel d.insidePart + 1) (nestingLevel d.outsidePart)
termination_by d.semilength
decreasing_by all_goals first
  | exact DyckWord.semilength_insidePart_lt h | exact DyckWord.semilength_outsidePart_lt h
@[simp] theorem nestingLevel_zero : nestingLevel 0 = 0 := by rw [nestingLevel]; simp
theorem nestingLevel_of_ne_zero {d : DyckWord} (h : d ≠ 0) :
    nestingLevel d = max (nestingLevel d.insidePart + 1) (nestingLevel d.outsidePart) := by
  conv_lhs => rw [nestingLevel]; exact dite_eq_right_iff.mpr fun hc ↦ absurd hc h
/-- Nesting level distributes over Dyck word concatenation as `max`. -/
@[simp] theorem nestingLevel_add (d₁ d₂ : DyckWord) :
    nestingLevel (d₁ + d₂) = max (nestingLevel d₁) (nestingLevel d₂) := by
  by_cases h₁ : d₁ = 0; · subst h₁; simp
  · have hne : d₁ + d₂ ≠ 0 := fun h ↦ by
      have := congrArg DyckWord.semilength h; have := d₁.two_mul_semilength_eq_length
      have := List.length_pos_iff.mpr (DyckWord.toList_ne_nil.mpr h₁)
      rw [DyckWord.semilength_add, DyckWord.semilength_zero] at *; omega
    rw [nestingLevel_of_ne_zero hne, nestingLevel_of_ne_zero h₁, DyckWord.insidePart_add h₁,
      DyckWord.outsidePart_add h₁, nestingLevel_add d₁.outsidePart d₂, max_assoc]
termination_by d₁.semilength
decreasing_by exact DyckWord.semilength_outsidePart_lt h₁
@[simp] theorem nestingLevel_nest (d : DyckWord) : nestingLevel d.nest = nestingLevel d + 1 := by
  rw [nestingLevel_of_ne_zero d.nest_ne_zero, DyckWord.insidePart_nest,
    DyckWord.outsidePart_nest, nestingLevel_zero]; exact max_eq_left (Nat.zero_le _)

/-- Equivalence between `DyckWord.HeightBounded` and `nestingLevel d ≤ N`. -/
theorem heightBounded_iff_nestingLevel_le (d : DyckWord) (N : ℕ) :
    d.HeightBounded N ↔ nestingLevel d ≤ N := by
  by_cases h : d = 0; · subst h; simp
  · conv_lhs => rw [← DyckWord.nest_insidePart_add_outsidePart h, DyckWord.heightBounded_add_iff]
    rw [nestingLevel_of_ne_zero h, max_le_iff]
    cases N with
    | zero => simp
    | succ M =>
      rw [DyckWord.heightBounded_nest_iff, heightBounded_iff_nestingLevel_le d.insidePart M,
        heightBounded_iff_nestingLevel_le d.outsidePart (M + 1)]; omega
termination_by d.semilength
decreasing_by all_goals first
  | exact DyckWord.semilength_insidePart_lt h | exact DyckWord.semilength_outsidePart_lt h
/-- Exact characterization of `nestingLevel d = N` via `DyckWord.HeightBounded`. -/
theorem nestingLevel_eq_iff (d : DyckWord) (N : ℕ) :
    nestingLevel d = N ↔ d.HeightBounded N ∧ (N = 0 ∨ ¬ d.HeightBounded (N - 1)) := by
  rw [heightBounded_iff_nestingLevel_le]
  cases N with | zero => simp | succ M => rw [heightBounded_iff_nestingLevel_le]; omega

/-! ### 2. Word lengths and the infinite sequence `dSeq` -/

/-- Exact length formula `(xSeq n).length = 6 * 4 ^ n - 4`. -/
@[simp] theorem length_xSeq (n : ℕ) : (xSeq n).length = 6 * 4 ^ n - 4 := by
  induction n with
  | zero => decide
  | succ n ih => have := Nat.one_le_pow n 4 (by decide); simp [xSeq_succ, ih, pow_succ]; omega
/-- Exact length formula `(ySeq n).length = 6 * 4 ^ n`. -/
@[simp] theorem length_ySeq (n : ℕ) : (ySeq n).length = 6 * 4 ^ n := by
  have := Nat.one_le_pow n 4 (by decide); simp [ySeq_def, length_xSeq]; omega

/-- Finite prefix `01 · y_0 · ... · y_{n-1}` of `dSeq`. -/
def dPrefix : ℕ → List Bool | 0 => [false, true] | n + 1 => dPrefix n ++ ySeq n
@[simp] theorem dPrefix_zero : dPrefix 0 = [false, true] := rfl
theorem dPrefix_succ (n : ℕ) : dPrefix (n + 1) = dPrefix n ++ ySeq n := rfl
@[simp] theorem length_dPrefix (n : ℕ) : (dPrefix n).length = 2 * 4 ^ n := by
  induction n with | zero => decide | succ n ih => simp [dPrefix_succ, ih, pow_succ]; omega
theorem dPrefix_isPrefix_succ (n : ℕ) : dPrefix n <+: dPrefix (n + 1) := ⟨ySeq n, rfl⟩
theorem dPrefix_isPrefix_of_le {m n : ℕ} (h : m ≤ n) : dPrefix m <+: dPrefix n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_rfl | succ n _ ih => exact ih.trans (dPrefix_isPrefix_succ n)
private theorem lt_two_mul_four_pow (k : ℕ) : k < 2 * 4 ^ (k + 1) := by
  induction k with | zero => decide | succ k ih => rw [pow_succ]; omega

/-- The infinite binary sequence `d = 01 y_0 y_1 y_2 ...`. -/
def dSeq (k : ℕ) : Bool :=
  (dPrefix (k + 1))[k]'(by rw [length_dPrefix]; exact lt_two_mul_four_pow k)
theorem getElem_dPrefix_eq_dSeq {n k : ℕ} (hk : k < (dPrefix n).length) :
    (dPrefix n)[k]'hk = dSeq k := by
  dsimp [dSeq]; rcases le_or_gt n (k + 1) with hle | hlt
  · exact (dPrefix_isPrefix_of_le hle).getElem hk
  · exact ((dPrefix_isPrefix_of_le hlt.le).getElem _).symm
theorem map_range_dSeq_eq_dPrefix (n : ℕ) : (List.range (2 * 4 ^ n)).map dSeq = dPrefix n :=
  List.ext_getElem (by simp) fun i _ hi₂ ↦ by
    rw [List.getElem_map, List.getElem_range]; exact (getElem_dPrefix_eq_dSeq hi₂).symm
@[simp] theorem dSeq_zero : dSeq 0 = false :=
  (getElem_dPrefix_eq_dSeq (n := 0) (k := 0) (by decide)).symm
@[simp] theorem dSeq_one : dSeq 1 = true :=
  (getElem_dPrefix_eq_dSeq (n := 0) (k := 1) (by decide)).symm
/-- Block extraction: `y_n = d[2 * 4 ^ n .. 2 * 4 ^ (n + 1) - 1]`. -/
theorem dSeq_slice_ySeq (n : ℕ) :
    (List.range (6 * 4 ^ n)).map (fun j ↦ dSeq (2 * 4 ^ n + j)) = ySeq n := by
  refine List.ext_getElem? fun j ↦ ?_
  rcases lt_or_ge j (6 * 4 ^ n) with hj | hj
  · have hlt : 2 * 4 ^ n + j < (dPrefix (n + 1)).length := by
      rw [length_dPrefix, pow_succ]; omega
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
      ← getElem_dPrefix_eq_dSeq hlt, ← List.getElem?_eq_getElem hlt, dPrefix_succ,
      List.getElem?_append_right (by rw [length_dPrefix]; omega),
      length_dPrefix, Nat.add_sub_cancel_left]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-! ### 3. Difference index set `I` and uniqueness of `dSeq` -/

/-- The index set `I = {2} ∪ {2 * 4^n - 2 | n ≥ 1} ∪ {2 * 4^n + 1 | n ≥ 1}`. -/
def diffIndexSet : Set ℕ :=
  {2} ∪ {k : ℕ | ∃ n ≥ 1, k = 2 * 4 ^ n - 2} ∪ {k : ℕ | ∃ n ≥ 1, k = 2 * 4 ^ n + 1}
/-- Membership characterization for `diffIndexSet`. -/
theorem mem_diffIndexSet_iff (k : ℕ) :
    k ∈ diffIndexSet ↔
      k = 2 ∨ (∃ n ≥ 1, k = 2 * 4 ^ n - 2) ∨ (∃ n ≥ 1, k = 2 * 4 ^ n + 1) := by
  simp only [diffIndexSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_assoc]

/-- Application of `μ^2` to an infinite binary sequence `w : ℕ → Bool`. -/
def mu2Seq (w : ℕ → Bool) (n : ℕ) : Bool :=
  (muWord^[2] [w (n / 4)])[n % 4]'(by rw [length_muWord_sq]; exact Nat.mod_lt n (by decide))
private theorem getElem?_muWord_sq (w : List Bool) (j : ℕ) :
    (muWord^[2] w)[j]? = if j % 4 = 0 ∨ j % 4 = 3 then w[j / 4]? else w[j / 4]?.map (!·) := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h
  · conv_lhs => rw [show j = 2 * (2 * (j / 4)) by omega, getElem?_muWord_even,
      getElem?_muWord_even]
    simp [h]
  · conv_lhs => rw [show j = 2 * (2 * (j / 4)) + 1 by omega, getElem?_muWord_odd,
      getElem?_muWord_even]
    simp [h]
  · conv_lhs => rw [show j = 2 * (2 * (j / 4) + 1) by omega, getElem?_muWord_even,
      getElem?_muWord_odd]
    simp [h]
  · conv_lhs => rw [show j = 2 * (2 * (j / 4) + 1) + 1 by omega, getElem?_muWord_odd,
      getElem?_muWord_odd]
    simp [h, Option.map_map, Function.comp_def]
/-- Pointwise evaluation formula for `mu2Seq`. -/
@[simp] theorem mu2Seq_apply (w : ℕ → Bool) (n : ℕ) :
    mu2Seq w n = if n % 4 = 0 ∨ n % 4 = 3 then w (n / 4) else !w (n / 4) := by
  refine Option.some.inj ?_
  have h := getElem?_muWord_sq [w (n / 4)] (n % 4)
  have hm : n % 4 < 4 := Nat.mod_lt n (by decide)
  rw [List.getElem?_eq_getElem (by rw [length_muWord_sq]; simpa using hm)] at h
  simp only [Nat.div_eq_of_lt hm, List.getElem?_cons_zero, Option.map_some, Nat.mod_mod] at h
  rw [mu2Seq, h]; split_ifs <;> rfl

private theorem getElem?_sandwich_diff_iff (M : List Bool) {j : ℕ} (hj : j < M.length + 4) :
    (([false, false] ++ M ++ [true, true])[j]? ≠
      ([false, true] ++ M ++ [false, true])[j]?) ↔ j = 1 ∨ j = M.length + 2 := by
  rcases j with _ | _ | j <;> simp only [List.cons_append, List.nil_append,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  · simp
  · simp
  · rcases lt_or_ge j M.length with hm | hm
    · rw [List.getElem?_append_left hm, List.getElem?_append_left hm]; simp; omega
    · rcases (by omega : j = M.length ∨ j = M.length + 1) with rfl | rfl <;> simp

private theorem dPrefix_succ_diff_mu2 (i k : ℕ) (hk : k < 2 * 4 ^ (i + 1)) :
    ((dPrefix (i + 1))[k]? ≠ (muWord^[2] (dPrefix i))[k]?) ↔ k ∈ diffIndexSet := by
  have hp4 : ∀ a b : ℕ, a ≤ b → 4 ^ a ≤ 4 ^ b := fun _ _ ↦ Nat.pow_le_pow_right (by decide)
  induction i with
  | zero =>
    have hmu : muWord^[2] (dPrefix 0) = [false, true, true, false, true, false, false, true] := by
      simp [Function.iterate_succ_apply']
    have h8 : ∀ x : Fin 8, ([false, true, false, false, true, false, true, true][x.1]? ≠
        [false, true, true, false, true, false, false, true][x.1]?) ↔ x.1 = 2 ∨ x.1 = 6 := by
      decide
    have hlt8 : k ∈ diffIndexSet ↔ k = 2 ∨ k = 6 := by
      rw [mem_diffIndexSet_iff]
      refine ⟨?_, fun h ↦ h.elim Or.inl fun h ↦ Or.inr (Or.inl ⟨1, le_rfl, h ▸ rfl⟩)⟩
      rintro (rfl | ⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩); · exact Or.inl rfl
      · rcases eq_or_ne n 1 with rfl | _; · right; decide
        · have := hp4 2 n (by omega); omega
      · have := hp4 1 n hn; omega
    rw [hmu, dPrefix_succ, dPrefix_zero, ySeq_zero, hlt8]; exact h8 ⟨k, hk⟩
  | succ i ih =>
    have hcomp :
        muWord^[2] (dPrefix (i + 1)) = muWord^[2] (dPrefix i) ++ muWord^[2] (ySeq i) := by
      rw [dPrefix_succ, Function.iterate_succ_apply', Function.iterate_one, muWord_append,
        muWord_append]; rfl
    have hmul : (muWord^[2] (dPrefix i)).length = 2 * 4 ^ (i + 1) := by
      rw [length_muWord_sq, length_dPrefix, pow_succ]; ring
    by_cases hklo : k < 2 * 4 ^ (i + 1)
    · rw [dPrefix_succ, List.getElem?_append_left (by rw [length_dPrefix]; exact hklo), hcomp,
        List.getElem?_append_left (hmul ▸ hklo)]
      exact ih hklo
    · set j := k - 2 * 4 ^ (i + 1)
      have h1 : ySeq (i + 1) = [false, false] ++ xSeq (i + 1) ++ [true, true] := rfl
      have h2 : muWord^[2] (ySeq i) = [false, true] ++ xSeq (i + 1) ++ [false, true] := by
        rw [ySeq_def, Function.iterate_succ_apply', Function.iterate_one, xSeq_succ]
        simp [List.append_assoc]
      have := Nat.one_le_pow (i + 1) 4 (by decide)
      have hjlen : j < (xSeq (i + 1)).length + 4 := by
        rw [length_xSeq]; rw [pow_succ] at hk; omega
      have hint : k ∈ diffIndexSet ↔ j = 1 ∨ j = 6 * 4 ^ (i + 1) - 2 := by
        have hp42 : 4 ^ (i + 2) = 4 * 4 ^ (i + 1) := pow_succ' 4 (i + 1)
        have := Nat.one_le_pow i 4 (by decide); rw [mem_diffIndexSet_iff]; constructor
        · rintro (rfl | ⟨n, _, rfl⟩ | ⟨n, _, rfl⟩)
          · have := hp4 1 (i + 1) (by omega); omega
          · rcases Nat.lt_trichotomy n (i + 2) with h | rfl | h
            · have := hp4 n (i + 1) (by omega); omega
            · right; omega
            · have := hp4 (i + 3) n (by omega); rw [pow_succ' 4 (i + 2)] at this; omega
          · rcases Nat.lt_trichotomy n (i + 1) with h | rfl | h
            · have := hp4 n i (by omega); rw [pow_succ' 4 i] at hklo; omega
            · left; omega
            · have := hp4 (i + 2) n (by omega); omega
        · rintro (h | h) <;> [exact Or.inr (Or.inr ⟨i + 1, by omega, by omega⟩);
            exact Or.inr (Or.inl ⟨i + 2, by omega, by omega⟩)]
      rw [dPrefix_succ, List.getElem?_append_right (by rw [length_dPrefix]; omega),
        length_dPrefix, hcomp, List.getElem?_append_right (hmul ▸ by omega), hmul, h1, h2,
        getElem?_sandwich_diff_iff (xSeq (i + 1)) hjlen, length_xSeq, hint, pow_succ]
      omega

/-- `dSeq` differs from `mu2Seq dSeq` precisely on `diffIndexSet`. -/
theorem dSeq_ne_mu2Seq_iff (k : ℕ) : dSeq k ≠ mu2Seq dSeq k ↔ k ∈ diffIndexSet := by
  have hk := lt_two_mul_four_pow k
  have hk1 : k < (dPrefix (k + 1)).length := length_dPrefix (k + 1) ▸ hk
  have h1 : (dPrefix (k + 1))[k]? = some (dSeq k) :=
    (List.getElem?_eq_getElem hk1).trans (congrArg some (getElem_dPrefix_eq_dSeq hk1))
  have hkd : k / 4 < (dPrefix k).length := by
    rw [length_dPrefix]; have := hk; rw [pow_succ] at this; omega
  have h2 : (muWord^[2] (dPrefix k))[k]? = some (mu2Seq dSeq k) := by
    rw [getElem?_muWord_sq, List.getElem?_eq_getElem hkd, getElem_dPrefix_eq_dSeq hkd,
      mu2Seq_apply]
    split_ifs <;> rfl
  simpa only [h1, h2, ne_eq, Option.some.injEq] using dPrefix_succ_diff_mu2 k k hk

/-- Uniqueness: `dSeq` is the unique binary sequence starting with `false` that differs from
its `μ^2`-image precisely on `diffIndexSet`. -/
theorem eq_dSeq_of_diffIndexSet {w : ℕ → Bool} (hw0 : w 0 = false)
    (hdiff : ∀ k : ℕ, w k ≠ mu2Seq w k ↔ k ∈ diffIndexSet) : w = dSeq := by
  funext k; induction k using Nat.strong_induction_on with | ind k ih => cases k with
  | zero => exact hw0.trans dSeq_zero.symm
  | succ k =>
    have hw_div := ih ((k + 1) / 4) (Nat.div_lt_self (Nat.succ_pos k) (by decide))
    have heqv : (w (k + 1) ≠ mu2Seq dSeq (k + 1)) ↔ (dSeq (k + 1) ≠ mu2Seq dSeq (k + 1)) := by
      simpa only [mu2Seq_apply, hw_div] using
        (hdiff (k + 1)).trans (dSeq_ne_mu2Seq_iff (k + 1)).symm
    revert heqv; cases w (k + 1) <;> cases dSeq (k + 1) <;> cases mu2Seq dSeq (k + 1) <;> decide

/-! ### 4. The 10-state DFAO `ddDFAO` for `dSeq` -/

/-- Canonical most-significant-first binary digit expansion in `Fin 2`. -/
def digitsRev (n : ℕ) : List (Fin 2) := ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse
@[simp] theorem digitsRev_zero : digitsRev 0 = [] := by simp [digitsRev]
theorem digitsRev_two_mul {n : ℕ} (hn : n ≠ 0) : digitsRev (2 * n) = digitsRev n ++ [0] := by
  have hd := Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero hn)
  simp only [digitsRev, hd, List.map_cons, List.reverse_cons]; rfl
theorem digitsRev_two_mul_add_one (n : ℕ) : digitsRev (2 * n + 1) = digitsRev n ++ [1] := by
  have hd : Nat.digits 2 (2 * n + 1) = 1 :: Nat.digits 2 n := by
    rw [add_comm]; simpa using Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))
  simp only [digitsRev, hd, List.map_cons, List.reverse_cons]; rfl
private theorem dfao_eval_digitsRev_two_mul {Q O : Type*} (M : TauCeti.DFAO (Fin 2) Q O)
    (h0 : M.step M.start 0 = M.start) (n : ℕ) :
    M.eval (digitsRev (2 * n)) = M.step (M.eval (digitsRev n)) 0 := by
  by_cases hn : n = 0; · subst hn; simp [TauCeti.DFAO.eval_nil, h0]
  · rw [digitsRev_two_mul hn, TauCeti.DFAO.eval_append_singleton]
private theorem dfao_eval_digitsRev_two_mul_add_one {Q O : Type*} (M : TauCeti.DFAO (Fin 2) Q O)
    (n : ℕ) : M.eval (digitsRev (2 * n + 1)) = M.step (M.eval (digitsRev n)) 1 := by
  rw [digitsRev_two_mul_add_one, TauCeti.DFAO.eval_append_singleton]
private theorem dfao_eval_div_two {Q O : Type*} (M : TauCeti.DFAO (Fin 2) Q O)
    (h0 : M.step M.start 0 = M.start) (n : ℕ) :
    M.eval (digitsRev n) =
      M.step (M.eval (digitsRev (n / 2))) ⟨n % 2, Nat.mod_lt n (by decide)⟩ := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · (conv_lhs => rw [show n = 2 * (n / 2) by omega, dfao_eval_digitsRev_two_mul M h0]); simp [h]
  · (conv_lhs => rw [show n = 2 * (n / 2) + 1 by omega, dfao_eval_digitsRev_two_mul_add_one M])
    simp [h]

/-- The 10-state DFAO generating `dSeq`. -/
def ddDFAO : TauCeti.DFAO (Fin 2) (Fin 10) Bool where
  step q a := match q.1, a.1 with
    | 0, 0 => 0 | 0, _ => 1 | 1, 0 => 2 | 1, _ => 3 | 2, 0 => 4 | 2, _ => 5
    | 3, 0 => 6 | 3, _ => 7 | 4, 0 => 2 | 4, _ => 8 | 5, 0 => 6 | 5, _ => 5
    | 6, 0 => 5 | 6, _ => 6 | 7, 0 => 9 | 7, _ => 3 | 8, 0 => 8 | 8, _ => 9
    | _, 0 => 9 | _, _ => 8
  start := 0
  output q := match q.1 with | 1 | 4 | 6 | 7 | 9 => true | _ => false

/-- Infinite binary sequence generated by `ddDFAO`. -/
def ddSeq (n : ℕ) : Bool := ddDFAO.output (ddDFAO.eval (digitsRev n))
@[simp] theorem ddSeq_zero : ddSeq 0 = false := by simp [ddSeq, ddDFAO]
theorem ddDFAO_eval_digitsRev_two_mul (n : ℕ) :
    ddDFAO.eval (digitsRev (2 * n)) = ddDFAO.step (ddDFAO.eval (digitsRev n)) 0 :=
  dfao_eval_digitsRev_two_mul ddDFAO rfl n
theorem ddDFAO_eval_digitsRev_two_mul_add_one (n : ℕ) :
    ddDFAO.eval (digitsRev (2 * n + 1)) = ddDFAO.step (ddDFAO.eval (digitsRev n)) 1 :=
  dfao_eval_digitsRev_two_mul_add_one ddDFAO n

private theorem ddDFAO_eval_eq_zero_iff (n : ℕ) : ddDFAO.eval (digitsRev n) = 0 ↔ n = 0 := by
  have hs : ∀ (q : Fin 10) (b : Fin 2), ddDFAO.step q b = 0 ↔ q = 0 ∧ b = 0 := by decide
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | _; · simp [ddDFAO]
    · have hih := ih (n / 2) (by omega)
      rw [dfao_eval_div_two ddDFAO rfl n, hs]; simp only [hih, Fin.ext_iff, Fin.val_zero]; omega
private theorem ddDFAO_eval_eq_one_iff (n : ℕ) : ddDFAO.eval (digitsRev n) = 1 ↔ n = 1 := by
  have hs : ∀ (q : Fin 10) (b : Fin 2), ddDFAO.step q b = 1 ↔ q = 0 ∧ b = 1 := by decide
  rw [dfao_eval_div_two ddDFAO rfl n, hs, ddDFAO_eval_eq_zero_iff, Fin.ext_iff]
  simp only [Fin.val_one]; omega

private theorem ddDFAO_eval_eq_two_four_iff (n : ℕ) :
    (ddDFAO.eval (digitsRev n) = 2 ↔ ∃ k : ℕ, n = 2 * 4 ^ k) ∧
      (ddDFAO.eval (digitsRev n) = 4 ↔ ∃ k : ℕ, n = 4 ^ (k + 1)) := by
  have hs2 : ∀ q (b : Fin 2), ddDFAO.step q b = 2 ↔ (q = 1 ∨ q = 4) ∧ b = 0 := by decide
  have hs4 : ∀ q (b : Fin 2), ddDFAO.step q b = 4 ↔ q = 2 ∧ b = 0 := by decide
  have hp : ∀ k, 0 < 4 ^ k := fun k ↦ Nat.pow_pos (by decide)
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | _
    · simp only [digitsRev_zero, TauCeti.DFAO.eval_nil, ddDFAO]
      exact ⟨⟨fun h ↦ absurd h (by decide), fun ⟨k, h⟩ ↦ by have := hp k; omega⟩,
        ⟨fun h ↦ absurd h (by decide), fun ⟨k, h⟩ ↦ by have := hp (k + 1); omega⟩⟩
    · have hih := ih (n / 2) (by omega)
      rw [dfao_eval_div_two ddDFAO rfl n, hs2, hs4, ddDFAO_eval_eq_one_iff,
        hih.1, hih.2, Fin.ext_iff]; simp only [Fin.val_zero]
      refine ⟨⟨?_, ?_⟩, ⟨fun ⟨⟨k, _⟩, _⟩ ↦ ⟨k, by rw [pow_succ]; omega⟩,
        fun ⟨k, hk⟩ ↦ by rw [pow_succ] at hk; exact ⟨⟨k, by omega⟩, by omega⟩⟩⟩
      · rintro ⟨_ | ⟨k, _⟩, _⟩ <;> [exact ⟨0, by omega⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩]
      · rintro ⟨k, hk⟩; refine ⟨?_, by omega⟩
        cases k with
        | zero => left; omega
        | succ k => right; exact ⟨k, by rw [pow_succ] at hk; omega⟩

private theorem ddDFAO_eval_eq_three_seven_iff (n : ℕ) :
    (ddDFAO.eval (digitsRev n) = 3 ↔ ∃ k ≥ 1, n = 4 ^ k - 1) ∧
      (ddDFAO.eval (digitsRev n) = 7 ↔ ∃ k ≥ 1, n = 2 * 4 ^ k - 1) := by
  have hs3 : ∀ q (b : Fin 2), ddDFAO.step q b = 3 ↔ (q = 1 ∨ q = 7) ∧ b = 1 := by decide
  have hs7 : ∀ q (b : Fin 2), ddDFAO.step q b = 7 ↔ q = 3 ∧ b = 1 := by decide
  have hp : ∀ k, 1 ≤ 4 ^ k := fun k ↦ Nat.one_le_pow k 4 (by decide)
  have h4 : ∀ k ≥ 1, 4 ≤ 4 ^ k := fun k hk ↦ Nat.pow_le_pow_right (by decide : 1 ≤ 4) hk
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases eq_or_ne n 0 with rfl | _
    · simp only [digitsRev_zero, TauCeti.DFAO.eval_nil, ddDFAO]
      exact ⟨⟨fun h ↦ absurd h (by decide), fun ⟨k, hk, _⟩ ↦ by have := h4 k hk; omega⟩,
        ⟨fun h ↦ absurd h (by decide), fun ⟨k, hk, _⟩ ↦ by have := h4 k hk; omega⟩⟩
    · have hih := ih (n / 2) (by omega)
      rw [dfao_eval_div_two ddDFAO rfl n, hs3, hs7, ddDFAO_eval_eq_one_iff,
        hih.1, hih.2, Fin.ext_iff]; simp only [Fin.val_one]
      refine ⟨⟨?_, ?_⟩, ⟨fun ⟨⟨k, hk, _⟩, _⟩ ↦ by have := hp k; exact ⟨k, hk, by omega⟩,
        fun ⟨k, hk, _⟩ ↦ by have := hp k; exact ⟨⟨k, hk, by omega⟩, by omega⟩⟩⟩
      · rintro ⟨_ | ⟨k, _, _⟩, _⟩
        · exact ⟨1, le_rfl, by omega⟩
        · have := hp k; exact ⟨k + 1, by omega, by rw [pow_succ]; omega⟩
      · rintro ⟨k, hk, h⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; cases m with
        | zero => exact ⟨Or.inl (by omega), by omega⟩
        | succ m =>
          have := hp (m + 1); rw [pow_succ] at h
          exact ⟨Or.inr ⟨m + 1, by omega, by omega⟩, by omega⟩

theorem ddDFAO_eval_eq_two_iff (n : ℕ) :
    ddDFAO.eval (digitsRev n) = 2 ↔ ∃ k : ℕ, n = 2 * 4 ^ k := (ddDFAO_eval_eq_two_four_iff n).1
theorem ddDFAO_eval_eq_seven_iff (n : ℕ) :
    ddDFAO.eval (digitsRev n) = 7 ↔ ∃ k ≥ 1, n = 2 * 4 ^ k - 1 :=
  (ddDFAO_eval_eq_three_seven_iff n).2

private theorem ddDFAO_step2_diff_iff :
    ∀ (q : Fin 10) (r : Fin 4),
      (ddDFAO.output (ddDFAO.step (ddDFAO.step q ⟨r.1 / 2, by omega⟩) ⟨r.1 % 2, by omega⟩) ≠
        if r.1 = 0 ∨ r.1 = 3 then ddDFAO.output q else !ddDFAO.output q) ↔
        ((q = 0 ∧ r.1 = 2) ∨ (q = 1 ∧ r.1 = 2) ∨ (q = 7 ∧ r.1 = 2) ∨ (q = 2 ∧ r.1 = 1)) := by
  decide

/-- Difference characterization of `ddSeq` against `mu2Seq ddSeq`. -/
theorem ddSeq_ne_mu2Seq_iff (k : ℕ) : ddSeq k ≠ mu2Seq ddSeq k ↔ k ∈ diffIndexSet := by
  have h1 : (⟨(k / 2) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(k % 4) / 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (⟨k % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = ⟨(k % 4) % 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hmod : ddDFAO.eval (digitsRev k) = ddDFAO.step (ddDFAO.step
      (ddDFAO.eval (digitsRev (k / 4))) ⟨(k % 4) / 2, by omega⟩) ⟨(k % 4) % 2, by omega⟩ := by
    rw [dfao_eval_div_two ddDFAO rfl k, dfao_eval_div_two ddDFAO rfl (k / 2),
      show k / 2 / 2 = k / 4 by omega, h1, h2]
  have hfin := ddDFAO_step2_diff_iff
    (ddDFAO.eval (digitsRev (k / 4))) ⟨k % 4, Nat.mod_lt k (by decide)⟩
  dsimp only at hfin; simp only [ddSeq, mu2Seq_apply]
  rw [hmod, hfin, mem_diffIndexSet_iff, ddDFAO_eval_eq_zero_iff, ddDFAO_eval_eq_one_iff,
    ddDFAO_eval_eq_seven_iff, ddDFAO_eval_eq_two_iff]
  constructor
  · rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨⟨m, _, _⟩, _⟩ | ⟨⟨m, _⟩, _⟩)
    · left; omega
    · right; left; exact ⟨1, le_rfl, by omega⟩
    · right; left; have := Nat.one_le_pow m 4 (by decide)
      exact ⟨m + 1, by omega, by rw [pow_succ]; omega⟩
    · right; right; exact ⟨m + 1, by omega, by rw [pow_succ]; omega⟩
  · rintro (rfl | ⟨n, hn1, hneq⟩ | ⟨n, hn1, hneq⟩)
    · left; decide
    · rcases eq_or_ne n 1 with rfl | _; · right; left; omega
      · right; right; left; have := Nat.one_le_pow (n - 1) 4 (by decide)
        rw [show n = (n - 1) + 1 by omega, pow_succ] at hneq
        exact ⟨⟨n - 1, by omega, by omega⟩, by omega⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      right; right; right; rw [pow_succ] at hneq; exact ⟨⟨m, by omega⟩, by omega⟩

/-- The 10-state DFAO `ddDFAO` generates `dSeq`. -/
theorem ddSeq_eq_dSeq (n : ℕ) : ddSeq n = dSeq n :=
  congrFun (eq_dSeq_of_diffIndexSet ddSeq_zero ddSeq_ne_mu2Seq_iff) n
/-- `dSeq` is `2`-automatic. -/
theorem isAutomatic_dSeq : TauCeti.IsAutomatic 2 dSeq := by
  rw [TauCeti.isAutomatic_iff_exists_dfao_reverse]
  exact ⟨Fin 10, inferInstance, ddDFAO, fun n ↦ (ddSeq_eq_dSeq n).symm⟩

/-! ### 5. Overlap-freeness of `ySeq n` -/

private def zSeq (n : ℕ) : List Bool :=
  [true, false, true] ++ muWord (xSeq n) ++ [true, false, true]
private theorem zSeq_reverse (n : ℕ) :
    (zSeq n).reverse = zSeq n ∧ List.bitCompl (xSeq n).reverse = xSeq n := by
  induction n with
  | zero => exact ⟨by simp [zSeq], by simp [List.bitCompl_def]⟩
  | succ n ih =>
    have hx : List.bitCompl (xSeq (n + 1)).reverse = xSeq (n + 1) := by
      rw [xSeq_succ]; change List.bitCompl (muWord (zSeq n)).reverse = muWord (zSeq n)
      rw [reverse_muWord, bitCompl_muWord, List.bitCompl_bitCompl, ih.1]
    exact ⟨by
      simp only [zSeq, List.reverse_append, List.append_assoc]; rw [reverse_muWord, hx]; rfl, hx⟩

/-- Palindrome-complement symmetry of `xSeq n`. -/
theorem bitCompl_reverse_xSeq (n : ℕ) : List.bitCompl (xSeq n).reverse = xSeq n :=
  (zSeq_reverse n).2
/-- Palindrome-complement symmetry of `ySeq n`. -/
theorem bitCompl_reverse_ySeq (n : ℕ) : List.bitCompl (ySeq n).reverse = ySeq n := by
  simp only [ySeq_def, List.bitCompl_def, List.reverse_append, List.map_append]
  have h : List.map (!·) (xSeq n).reverse = xSeq n := by
    simpa [List.bitCompl_def] using bitCompl_reverse_xSeq n
  simp [h]

private theorem muWord_ySeq (n : ℕ) : muWord (ySeq n) = [false] ++ zSeq n ++ [false] := by
  simp [ySeq_def, zSeq, List.append_assoc]
private theorem zSeq_prefix (n : ℕ) : [true, false, true, true, false, false] <+: zSeq n := by
  have hx : [true, false] <+: xSeq n := by
    cases n with
    | zero => exact List.prefix_rfl
    | succ n =>
      rw [xSeq_succ]; refine ⟨[false, true, true, false] ++ muWord (muWord (xSeq n)) ++
        [true, false, false, true, true, false], ?_⟩; simp
  obtain ⟨t, ht⟩ := hx
  exact ⟨[true] ++ muWord t ++ [true, false, true], by simp [zSeq, ← ht]⟩
private theorem muWord_zSeq_prefix (n : ℕ) :
    [true, false, false, true, true, false] <+: muWord (zSeq n) := by
  obtain ⟨t, ht⟩ := zSeq_prefix n
  exact ⟨muWord [true, false, false] ++ muWord t, by rw [← ht]; simp⟩

private theorem overlap_take_getElem? {v w : List Bool}
    (hp : v <+: w) (hov : List.IsWordOverlap v) :
    1 ≤ v.length / 2 ∧ 2 * (v.length / 2) < w.length ∧
      ∀ r ≤ v.length / 2, w[r]? = w[v.length / 2 + r]? := by
  rcases List.isWordOverlap_iff_take_eq_drop.mp hov with ⟨h3, hmod, htd⟩
  set L := v.length / 2; have hlen := hp.length_le; refine ⟨by omega, by omega, fun r hr ↦ ?_⟩
  have ht := congrArg (·[r]?) htd
  rw [show (v.length + 1) / 2 = L + 1 by omega, List.getElem?_take_of_lt (by omega),
    List.getElem?_drop] at ht
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), ht]

private theorem isOverlapFreeWord_iff_forall_index? {w : List Bool} :
    List.IsOverlapFreeWord w ↔
      ∀ s L : ℕ, 1 ≤ L → s + 2 * L < w.length →
        ¬ ∀ r ≤ L, w[s + r]? = w[s + L + r]? := by
  refine ⟨fun hw s L hL hbd heq ↦ ?_, fun h u ⟨p, q, hpq⟩ hov ↦ ?_⟩
  · let u := (w.drop s).take (2 * L + 1)
    have hu : u.length = 2 * L + 1 := by simp [u]; omega
    have htd : u.take ((u.length + 1) / 2) = u.drop (u.length / 2) := by
      rw [show (u.length + 1) / 2 = L + 1 by omega, show u.length / 2 = L by omega]
      refine List.ext_getElem? fun r ↦ ?_; rcases lt_or_ge r (L + 1) with hr | hr
      · rw [List.getElem?_take_of_lt hr, List.getElem?_drop, List.getElem?_take_of_lt (by omega),
          List.getElem?_take_of_lt (by omega), List.getElem?_drop, List.getElem?_drop,
          ← Nat.add_assoc]
        exact heq r (by omega)
      · rw [List.getElem?_eq_none (by simp [hu]; omega), List.getElem?_drop,
          List.getElem?_eq_none (by simp [hu]; omega)]
    exact hw u ((List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix)
      (List.isWordOverlap_iff_take_eq_drop.mpr ⟨by omega, by omega, htd⟩)
  · obtain ⟨hL, hbd, heq⟩ := overlap_take_getElem? (⟨q, rfl⟩ : u <+: u ++ q) hov
    have hlen : w.length = p.length + (u ++ q).length := by rw [← hpq]; simp
    have hpa : p ++ (u ++ q) = w := by simpa [List.append_assoc] using hpq
    refine h p.length (u.length / 2) hL (by omega) fun r hr ↦ ?_
    rw [← hpa, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    exact heq r hr

private theorem zSeq_adj_ne (n m : ℕ) (hm : 1 ≤ m) (hbd : 2 * m < (zSeq n).length) :
    (zSeq n)[2 * m - 1]? ≠ (zSeq n)[2 * m]? := by
  have h1 : ∀ j < (zSeq n).length, (muWord (ySeq n))[j + 1]? = (zSeq n)[j]? := fun j hj ↦ by
    rw [muWord_ySeq, List.singleton_append, List.cons_append, List.getElem?_cons_succ,
      List.getElem?_append_left hj]
  have hev : (muWord (ySeq n))[2 * m]? = (ySeq n)[m]? := getElem?_muWord_even _ m
  have hod : (muWord (ySeq n))[2 * m + 1]? = (ySeq n)[m]?.map (!·) := getElem?_muWord_odd _ m
  have hy : m < (ySeq n).length := by
    have hyl : (muWord (ySeq n)).length = (zSeq n).length + 2 := by rw [muWord_ySeq]; simp
    rw [length_muWord] at hyl; omega
  rw [← h1 (2 * m - 1) (by omega), show (2 * m - 1) + 1 = 2 * m by omega, ← h1 (2 * m) hbd,
    hev, hod, List.getElem?_eq_getElem hy, Option.map_some, ne_eq, Option.some.injEq]
  exact Bool.ne_not.mpr rfl

private theorem isOverlapFreeWord_cons_false_muWord_zSeq (n : ℕ)
    (hyn : List.IsOverlapFreeWord (ySeq n)) :
    List.IsOverlapFreeWord (false :: muWord (zSeq n)) := by
  have hμy : List.IsOverlapFreeWord (muWord (ySeq n)) :=
    List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr hyn
  have hz : List.IsOverlapFreeWord (zSeq n) := by
    rw [muWord_ySeq] at hμy; exact hμy.of_infix ⟨[false], [false], rfl⟩
  have hμz : List.IsOverlapFreeWord (muWord (zSeq n)) :=
    List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff.mpr hz
  rw [isOverlapFreeWord_iff_forall_index?]; intro s L hL hbound heq
  cases s with
  | succ s' =>
    have hb' : s' + 2 * L < (muWord (zSeq n)).length := by
      simp only [List.length_cons] at hbound; omega
    exact (isOverlapFreeWord_iff_forall_index?.mp hμz) s' L hL hb' fun r hr ↦ by
      simpa only [Nat.succ_add, List.getElem?_cons_succ] using heq r hr
  | zero =>
    simp only [Nat.zero_add, List.length_cons, length_muWord] at hbound heq
    obtain ⟨tμ, htμ⟩ := muWord_zSeq_prefix n; obtain ⟨tz, htz⟩ := zSeq_prefix n
    have hz6 : 6 ≤ (zSeq n).length := by rw [← htz]; simp
    have hμ05 : ∀ i < 6, (muWord (zSeq n))[i]? = ([true, false, false, true, true, false])[i]? :=
      fun i hi ↦ by rw [← htμ, List.getElem?_append_left (by simpa using hi)]
    have hz05 : ∀ i < 6, (zSeq n)[i]? = ([true, false, true, true, false, false])[i]? :=
      fun i hi ↦ by rw [← htz, List.getElem?_append_left (by simpa using hi)]
    have h0 : some false = (muWord (zSeq n))[L - 1]? := by
      have h := heq 0 (by omega); rw [show L = (L - 1) + 1 by omega] at h; simpa using h
    have hstep : ∀ j ≤ L - 1, (muWord (zSeq n))[j]? = (muWord (zSeq n))[L + j]? := fun j hj ↦ by
      have h := heq (j + 1) (by omega)
      rwa [List.getElem?_cons_succ, show L + (j + 1) = (L + j) + 1 by omega,
        List.getElem?_cons_succ] at h
    rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
    · set k := L / 2
      have hzk1 : (zSeq n)[k - 1]? = some true := by
        rw [show L - 1 = 2 * (k - 1) + 1 by omega, getElem?_muWord_odd] at h0
        cases hz : (zSeq n)[k - 1]? with
        | none => simp [hz] at h0 | some b => cases b <;> simp_all
      have hzs : ∀ j, 2 * j + 1 ≤ L → (zSeq n)[j]? = (zSeq n)[k + j]? := fun j hj ↦ by
        have h1 := hstep (2 * j) (by omega)
        rwa [getElem?_muWord_even, show L + 2 * j = 2 * (k + j) by omega,
          getElem?_muWord_even] at h1
      have hzk : (zSeq n)[k]? = some true := by
        have h0' := (hzs 0 (by omega)).symm; rwa [Nat.add_zero, hz05 0 (by decide)] at h0'
      by_cases hk1 : k = 1; · rw [hk1, hz05 1 (by decide)] at hzk; cases hzk
      · by_cases hk3 : k = 3
        · have hs2 := hzs 2 (by omega); rw [hk3, hz05 2 (by decide), hz05 5 (by decide)] at hs2
          cases hs2
        · rcases Nat.mod_two_eq_zero_or_one k with hke | hko
          · refine zSeq_adj_ne n (k / 2) (by omega) (by omega) ?_
            rw [show 2 * (k / 2) - 1 = k - 1 by omega, show 2 * (k / 2) = k by omega, hzk1, hzk]
          · refine zSeq_adj_ne n ((k + 3) / 2) (by omega) (by omega) ?_
            rw [show 2 * ((k + 3) / 2) - 1 = k + 2 by omega,
              show 2 * ((k + 3) / 2) = k + 3 by omega, ← hzs 2 (by omega), ← hzs 3 (by omega),
              hz05 2 (by decide), hz05 3 (by decide)]
            decide
    · rcases eq_or_ne L 1 with rfl | _
      · rw [Nat.sub_self, hμ05 0 (by decide)] at h0; cases h0
      · have hm : (L + 1) / 2 < (zSeq n).length := by omega
        have he1 := hstep 1 (by omega); have he2 := hstep 2 (by omega)
        rw [hμ05 1 (by decide), show L + 1 = 2 * ((L + 1) / 2) by omega, getElem?_muWord_even,
          List.getElem?_eq_getElem hm] at he1
        rw [hμ05 2 (by decide), show L + 2 = 2 * ((L + 1) / 2) + 1 by omega, getElem?_muWord_odd,
          List.getElem?_eq_getElem hm, Option.map_some] at he2
        rw [← Option.some.inj he1] at he2; cases he2

private theorem not_overlap_at_zero_ySeq_succ (n : ℕ) :
    ∀ L : ℕ, 1 ≤ L → 2 * L < (ySeq (n + 1)).length →
      ¬ ∀ r ≤ L, (ySeq (n + 1))[r]? = (ySeq (n + 1))[L + r]? := by
  intro L hL hbound heq; set w := ySeq (n + 1)
  have hw_eq : w = [false, false] ++ muWord (zSeq n) ++ [true, true] := by
    rw [show w = ySeq (n + 1) from rfl, ySeq_def, xSeq_succ]; rfl
  obtain ⟨tμ, htμ⟩ := muWord_zSeq_prefix n
  have hwp :
      [false, false, true, false, false, true, true, false] ++ (tμ ++ [true, true]) = w := by
    rw [hw_eq, ← htμ]; simp
  have hw07 : ∀ i < 8, w[i]? = ([false, false, true, false, false, true, true, false])[i]? :=
    fun i hi ↦ by rw [← hwp, List.getElem?_append_left (by simpa using hi)]
  have hlw : w.length = 2 * (zSeq n).length + 4 := by rw [hw_eq]; simp
  have h2L : 2 * L < w.length - 2 := by
    have h0 : some false = w[2 * L]? := by
      have h01 := (heq 0 (by omega)).trans (heq L le_rfl)
      rw [show L + L = 2 * L by omega, hw07 0 (by decide)] at h01; exact h01
    by_contra! hge; rw [hw_eq, List.getElem?_append_right (by simp at hge ⊢; omega)] at h0
    have hk : 2 * L - ([false, false] ++ muWord (zSeq n)).length < 2 := by
      rw [hw_eq] at hbound; simp at hbound ⊢; omega
    rcases (by omega : 2 * L - ([false, false] ++ muWord (zSeq n)).length = 0 ∨
      2 * L - ([false, false] ++ muWord (zSeq n)).length = 1) with h | h <;>
      rw [h] at h0 <;> cases h0
  have hL5 : 5 ≤ L := by
    by_contra! hlt; interval_cases L
    · have := heq 1 le_rfl; rw [hw07 1 (by decide), hw07 2 (by decide)] at this; cases this
    · have := heq 2 le_rfl; rw [hw07 2 (by decide), hw07 4 (by decide)] at this; cases this
    · have := heq 3 le_rfl; rw [hw07 3 (by decide), hw07 6 (by decide)] at this; cases this
    · have := heq 1 (by omega); rw [hw07 1 (by decide), hw07 5 (by decide)] at this; cases this
  have hff : ∀ s, s % 2 = 0 → 2 ≤ s → s + 1 < w.length - 2 →
      w[s]? = some false → w[s + 1]? = some false → False := fun s hev hs2 hsbd hA hB ↦ by
    have hμi : ∀ k, 2 ≤ k → k < w.length - 2 → w[k]? = (muWord (zSeq n))[k - 2]? :=
      fun k hk1 hk2 ↦ by
        rw [hw_eq, List.getElem?_append_left (by simp at hlw ⊢; omega),
          List.getElem?_append_right (by simp; omega)]; rfl
    rw [hμi s hs2 (by omega), show s - 2 = 2 * ((s - 2) / 2) by omega, getElem?_muWord_even] at hA
    rw [hμi (s + 1) (by omega) hsbd, show s + 1 - 2 = 2 * ((s - 2) / 2) + 1 by omega,
      getElem?_muWord_odd, hA] at hB
    cases hB
  rcases Nat.mod_two_eq_zero_or_one L with hLeven | hLodd
  · exact hff L hLeven (by omega) (by omega) ((heq 0 (by omega)).symm.trans (hw07 0 (by decide)))
      ((heq 1 (by omega)).symm.trans (hw07 1 (by decide)))
  · exact hff (L + 3) (by omega) (by omega) (by omega)
      ((heq 3 (by omega)).symm.trans (hw07 3 (by decide)))
      ((heq 4 (by omega)).symm.trans (hw07 4 (by decide)))

/-- Every `ySeq n` (`n ≥ 0`) is overlap-free. -/
theorem isOverlapFreeWord_ySeq (n : ℕ) : List.IsOverlapFreeWord (ySeq n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hcons := isOverlapFreeWord_cons_false_muWord_zSeq n ih
    have happ : List.IsOverlapFreeWord (muWord (zSeq n) ++ [true]) := by
      have hsym :
          List.bitCompl (false :: muWord (zSeq n)).reverse = muWord (zSeq n) ++ [true] := by
        rw [List.reverse_cons]
        have hc : List.bitCompl ((muWord (zSeq n)).reverse ++ [false]) =
            List.bitCompl (muWord (zSeq n)).reverse ++ [true] := by simp [List.bitCompl_def]
        rw [hc, reverse_muWord, bitCompl_muWord, List.bitCompl_bitCompl, (zSeq_reverse n).1]
      rwa [← hsym, List.isOverlapFreeWord_bitCompl_iff, List.isOverlapFreeWord_reverse_iff]
    have hw_eq : ySeq (n + 1) = [false, false] ++ muWord (zSeq n) ++ [true, true] := by
      rw [ySeq_def, xSeq_succ]; rfl
    have hpref : ∀ {v : List Bool}, v <+: ySeq (n + 1) → List.IsWordOverlap v → False :=
      fun hp hov ↦ by
        obtain ⟨hL, hbd, heq⟩ := overlap_take_getElem? hp hov
        exact not_overlap_at_zero_ySeq_succ n (_ / 2) hL hbd heq
    intro u ⟨p, q, hpq⟩ hov
    rcases eq_or_ne p [] with rfl | hp; · exact hpref ⟨q, by simpa using hpq⟩ hov
    · rcases eq_or_ne q [] with rfl | hq
      · have hrev := congrArg (fun l ↦ List.bitCompl l.reverse) hpq
        rw [List.append_nil, List.reverse_append, bitCompl_reverse_ySeq (n + 1)] at hrev
        have hov' : List.IsWordOverlap (List.bitCompl u.reverse) := by
          rcases List.isWordOverlap_iff.mp hov with ⟨a, x, rfl⟩
          exact List.isWordOverlap_iff.mpr ⟨!a, List.bitCompl x.reverse,
            by simp [List.bitCompl_def, List.reverse_append, List.append_assoc]⟩
        exact hpref ⟨List.bitCompl p.reverse, by simpa [List.bitCompl_def] using hrev⟩ hov'
      · obtain ⟨a, p', rfl⟩ := List.exists_cons_of_ne_nil hp
        rw [← List.dropLast_concat_getLast hq, hw_eq] at hpq
        have ha : a = false := by have := congrArg List.head? hpq; simpa using this
        have hb : q.getLast hq = true := by
          have := congrArg (fun l ↦ l.reverse.head?) hpq
          simpa [List.reverse_append, List.append_assoc] using this
        subst ha; rw [hb] at hpq
        have hpq1 : p' ++ u ++ q.dropLast = false :: muWord (zSeq n) ++ [true] :=
          List.append_cancel_right (show (p' ++ u ++ q.dropLast) ++ [true] =
            (false :: muWord (zSeq n) ++ [true]) ++ [true] by
            simpa [List.append_assoc] using (List.cons.inj hpq).2)
        rcases eq_or_ne q.dropLast [] with hq'_nil | hq'
        · have hp'_ne : p' ≠ [] := by
            intro hp0; subst hp0; rw [hq'_nil] at hpq1
            have hlen := congrArg List.length hpq1; obtain ⟨m, hm⟩ := hov.odd_length
            have hev : (false :: muWord (zSeq n) ++ [true]).length = 2 * (zSeq n).length + 2 := by
              simp
            simp only [List.length_nil, List.length_append, Nat.zero_add, hev] at hlen; omega
          obtain ⟨c, p'', rfl⟩ := List.exists_cons_of_ne_nil hp'_ne
          have hc : c = false := by have := congrArg List.head? hpq1; simpa using this
          subst hc; rw [hq'_nil] at hpq1
          exact happ u ⟨p'', [], by simpa [List.append_assoc] using hpq1⟩ hov
        · rw [← List.dropLast_concat_getLast hq'] at hpq1
          have hd : q.dropLast.getLast hq' = true := by
            have := congrArg (fun l ↦ l.reverse.head?) hpq1
            simpa [List.reverse_append, List.append_assoc] using this
          rw [hd] at hpq1
          exact hcons u ⟨p', q.dropLast.dropLast, List.append_cancel_right
            (by simpa only [List.append_assoc, List.cons_append] using hpq1)⟩ hov

/-! ### 6. Nesting transducer, 14-state `dnDFAO`, and exact nesting level `3` -/

/-- State transition / output map of the 5-state nesting transducer (`false = 0 ↦ U`,
`true = 1 ↦ D`, `4` absorbing overflow/underflow). -/
def nestTransducerStep (v : Fin 5) (b : Bool) : Fin 5 :=
  match v.1, b with
  | 0, false => 1 | 0, true => 4 | 1, false => 2 | 1, true => 0
  | 2, false => 3 | 2, true => 1 | 3, false => 4 | 3, true => 2 | _, _ => 4
/-- The 5-state `1`-uniform nesting transducer. -/
def nestTransducer : Computability.UniformTransducer (Fin 5) Bool (Fin 5) where
  step := nestTransducerStep; start := 0; output := nestTransducerStep

/-- The 14-state DFAO computing `nestTransducer.transduce dSeq`. -/
def dnDFAO : TauCeti.DFAO (Fin 2) (Fin 14) (Fin 5) where
  step q a := match q.1, a.1 with
    | 0, 0 => 0  | 0, _ => 1  | 1, 0 => 2  | 1, _ => 3  | 2, 0 => 4  | 2, _ => 5
    | 3, 0 => 6  | 3, _ => 7  | 4, 0 => 2  | 4, _ => 8  | 5, 0 => 6  | 5, _ => 5
    | 6, 0 => 9  | 6, _ => 10 | 7, 0 => 11 | 7, _ => 3  | 8, 0 => 12 | 8, _ => 13
    | 9, 0 => 6  | 9, _ => 5  | 10, 0 => 9 | 10, _ => 10 | 11, 0 => 11 | 11, _ => 8
    | 12, 0 => 12 | 12, _ => 13 | _, 0 => 11 | _, _ => 8
  start := 0
  output q := match q.1 with
    | 1 | 7 => 0 | 0 | 2 | 4 | 6 | 11 => 1 | 3 | 5 | 8 | 10 | 13 => 2 | _ => 3
/-- Infinite sequence generated by `dnDFAO`. -/
def dnSeq (n : ℕ) : Fin 5 := dnDFAO.output (dnDFAO.eval (digitsRev n))

private def dnProj (q : Fin 14) : Fin 10 := match q.1 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 6
  | 7 => 7 | 8 => 8 | 9 => 5 | 10 => 6 | 11 => 9 | 12 => 8 | _ => 9
private theorem dnProj_step : ∀ (q : Fin 14) (a : Fin 2),
    dnProj (dnDFAO.step q a) = ddDFAO.step (dnProj q) a := by decide
private theorem dnProj_eval (w : List (Fin 2)) : dnProj (dnDFAO.eval w) = ddDFAO.eval w := by
  have h : ∀ q w, dnProj (dnDFAO.evalFrom q w) = ddDFAO.evalFrom (dnProj q) w := fun q w ↦ by
    induction w generalizing q <;> simp [TauCeti.DFAO.evalFrom_cons, dnProj_step, *]
  rw [TauCeti.DFAO.eval_eq_evalFrom, TauCeti.DFAO.eval_eq_evalFrom]; exact h dnDFAO.start w

private def stepRed (r : ℕ) : ℕ := if r < 2 then r else 2 + r % 2
private theorem dnDFAO_step_iter_red (a : Fin 2) (r : ℕ) (q : Fin 14) :
    (fun s ↦ dnDFAO.step s a)^[r] q = (fun s ↦ dnDFAO.step s a)^[stepRed r] q := by
  have h4 : ∀ (b : Fin 2) (s : Fin 14),
      (fun x ↦ dnDFAO.step x b)^[4] s = (fun x ↦ dnDFAO.step x b)^[2] s := by decide
  induction r using Nat.strong_induction_on with | ind r ih =>
    by_cases hr : r < 4; · rw [show stepRed r = r by dsimp [stepRed]; split_ifs <;> omega]
    · conv_lhs => rw [show r = (r - 4) + 4 by omega, Function.iterate_add_apply, h4 a,
        ← Function.iterate_add_apply, show (r - 4) + 2 = r - 2 by omega]
      rw [ih (r - 2) (by omega),
        show stepRed (r - 2) = stepRed r by dsimp [stepRed]; split_ifs <;> omega]

private theorem exists_succ_binary_carry (n : ℕ) :
    ∃ r m : ℕ, n = 2 ^ r * (2 * m) + (2 ^ r - 1) ∧ n + 1 = 2 ^ r * (2 * m + 1) := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with hev | hod; · exact ⟨0, n / 2, by omega, by omega⟩
    · obtain ⟨r, m, hm1, hm2⟩ := ih (n / 2) (by omega)
      have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      refine ⟨r + 1, m, ?_, by rw [show n + 1 = 2 * (n / 2 + 1) by omega, hm2, pow_succ']; ring⟩
      rw [show n = 2 * (n / 2) + 1 by omega, hm1, pow_succ']
      zify [hp, show 1 ≤ 2 * 2 ^ r by omega]; ring

private theorem dnDFAO_carry_pair : ∀ (q : Fin 14) (r : Fin 4),
    dnDFAO.output ((fun s ↦ dnDFAO.step s 0)^[r.1] (dnDFAO.step q 1)) =
      nestTransducerStep
        (dnDFAO.output ((fun s ↦ dnDFAO.step s 1)^[r.1] (dnDFAO.step q 0)))
        (ddDFAO.output (dnProj ((fun s ↦ dnDFAO.step s 0)^[r.1] (dnDFAO.step q 1)))) := by
  decide
private theorem dnDFAO_eval_iterate (r m : ℕ) :
    dnDFAO.eval (digitsRev (2 ^ r * (2 * m) + (2 ^ r - 1))) =
      (fun s ↦ dnDFAO.step s 1)^[r] (dnDFAO.step (dnDFAO.eval (digitsRev m)) 0) ∧
    dnDFAO.eval (digitsRev (2 ^ r * (2 * m + 1))) =
      (fun s ↦ dnDFAO.step s 0)^[r] (dnDFAO.step (dnDFAO.eval (digitsRev m)) 1) := by
  induction r with
  | zero => exact ⟨by simpa using dfao_eval_digitsRev_two_mul dnDFAO rfl m,
      by simpa using dfao_eval_digitsRev_two_mul_add_one dnDFAO m⟩
  | succ r ih =>
    have hp : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have h1 : 2 ^ (r + 1) * (2 * m) + (2 ^ (r + 1) - 1) =
        2 * (2 ^ r * (2 * m) + (2 ^ r - 1)) + 1 := by
      rw [pow_succ']; zify [hp, show 1 ≤ 2 * 2 ^ r by omega]; ring
    have h2 : 2 ^ (r + 1) * (2 * m + 1) = 2 * (2 ^ r * (2 * m + 1)) := by rw [pow_succ']; ring
    exact ⟨by rw [h1, dfao_eval_digitsRev_two_mul_add_one dnDFAO, ih.1,
        Function.iterate_succ_apply'],
      by rw [h2, dfao_eval_digitsRev_two_mul dnDFAO rfl, ih.2, Function.iterate_succ_apply']⟩

/-- The output of `nestTransducer` on `dSeq` equals `dnSeq`. -/
theorem nestTransducer_transduce_dSeq_eq_dnSeq (n : ℕ) :
    nestTransducer.transduce dSeq n = dnSeq n := by
  induction n with
  | zero => rw [Computability.UniformTransducer.transduce_zero, dSeq_zero]; simp [nestTransducer,
      nestTransducerStep, dnSeq, digitsRev_zero, dnDFAO]
  | succ n ih =>
    rw [Computability.UniformTransducer.transduce_apply,
      show nestTransducer.stateAt dSeq (n + 1) = nestTransducer.transduce dSeq n from rfl, ih]
    change nestTransducerStep (dnSeq n) (dSeq (n + 1)) = dnSeq (n + 1)
    rw [← ddSeq_eq_dSeq (n + 1)]; simp only [dnSeq, ddSeq, ← dnProj_eval (digitsRev (n + 1))]
    obtain ⟨r, m, hm1, hm2⟩ := exists_succ_binary_carry n
    rw [hm2, hm1, (dnDFAO_eval_iterate r m).1, (dnDFAO_eval_iterate r m).2,
      dnDFAO_step_iter_red 1 r, dnDFAO_step_iter_red 0 r]
    exact (dnDFAO_carry_pair (dnDFAO.eval (digitsRev m))
      ⟨stepRed r, by dsimp [stepRed]; split_ifs <;> omega⟩).symm

/-- `nestTransducer.transduce dSeq` never outputs `4`. -/
theorem nestTransducer_transduce_dSeq_ne_four (n : ℕ) :
    nestTransducer.transduce dSeq n ≠ 4 := by
  rw [nestTransducer_transduce_dSeq_eq_dnSeq]
  exact (by decide : ∀ q : Fin 14, dnDFAO.output q ≠ 4) _

/-- `nestTransducer.transduce dSeq k = 0` iff `k = 2 * 4 ^ i - 1`. -/
theorem nestTransducer_transduce_dSeq_eq_zero_iff (k : ℕ) :
    nestTransducer.transduce dSeq k = 0 ↔ ∃ i : ℕ, k = 2 * 4 ^ i - 1 := by
  rw [nestTransducer_transduce_dSeq_eq_dnSeq, dnSeq]
  have hout : ∀ q : Fin 14, dnDFAO.output q = 0 ↔ dnProj q = 1 ∨ dnProj q = 7 := by decide
  rw [hout, dnProj_eval, ddDFAO_eval_eq_one_iff, ddDFAO_eval_eq_seven_iff]
  refine ⟨by rintro (rfl | ⟨i, _, rfl⟩) <;> [exact ⟨0, rfl⟩; exact ⟨i, rfl⟩], ?_⟩
  rintro ⟨i, rfl⟩; cases i with
  | zero => left; rfl | succ i => right; exact ⟨i + 1, by omega, rfl⟩

private theorem dnSeq_three_mul_four_pow (i : ℕ) (hi : 1 ≤ i) : dnSeq (3 * 4 ^ i) = 3 := by
  have heval : ∀ j ≥ 1, dnDFAO.eval (digitsRev (3 * 4 ^ j)) = 9 := by
    intro j hj; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj; induction m with
    | zero =>
      rw [show 3 * 4 ^ (0 + 1) = 2 * (2 * (2 * (2 * 0 + 1) + 1)) by rfl,
        dfao_eval_digitsRev_two_mul dnDFAO rfl, dfao_eval_digitsRev_two_mul dnDFAO rfl,
        dfao_eval_digitsRev_two_mul_add_one dnDFAO, dfao_eval_digitsRev_two_mul_add_one dnDFAO]
      simp [dnDFAO]
    | succ m ih =>
      rw [show 3 * 4 ^ (m + 1 + 1) = 2 * (2 * (3 * 4 ^ (m + 1))) by rw [pow_succ]; ring,
        dfao_eval_digitsRev_two_mul dnDFAO rfl, dfao_eval_digitsRev_two_mul dnDFAO rfl,
        ih (by omega)]; rfl
  rw [dnSeq, heval i hi]; rfl

/-- Between any two zeros `m < n` of `dnSeq` with `m ≥ 7`, there exists `t` with `dnSeq t = 3`. -/
theorem dnSeq_exists_three_between_zeros {m n : ℕ} (hm7 : 7 ≤ m) (hmn : m < n)
    (hm0 : dnSeq m = 0) (hn0 : dnSeq n = 0) :
    ∃ t : ℕ, m < t ∧ t < n ∧ dnSeq t = 3 := by
  rw [← nestTransducer_transduce_dSeq_eq_dnSeq,
    nestTransducer_transduce_dSeq_eq_zero_iff] at hm0 hn0
  obtain ⟨i, rfl⟩ := hm0; obtain ⟨j, rfl⟩ := hn0
  have hi1 : 1 ≤ i := by by_contra! hlt; rw [show i = 0 by omega] at hm7; omega
  have hij : i < j := by
    by_contra! hle; have := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hle; omega
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 4) hij; rw [pow_succ] at hpow
  have hj4 : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
  exact ⟨3 * 4 ^ i, by omega, by omega, dnSeq_three_mul_four_pow i hi1⟩

private theorem stateAt_dSeq_ne_four (k : ℕ) : nestTransducer.stateAt dSeq k ≠ 4 := by
  cases k with | zero => decide | succ k => exact nestTransducer_transduce_dSeq_ne_four k

private theorem count_dSeq_prefix_eq_stateAt (k : ℕ) :
    ((List.range k).map dSeq).count true ≤ ((List.range k).map dSeq).count false ∧
      ((List.range k).map dSeq).count false - ((List.range k).map dSeq).count true =
        (nestTransducer.stateAt dSeq k).1 := by
  have hfalse : ∀ q : Fin 5, q ≠ 4 → nestTransducer.step q false ≠ 4 →
      (nestTransducer.step q false).1 = q.1 + 1 := by decide
  have htrue : ∀ q : Fin 5, q ≠ 4 → q ≠ 0 → nestTransducer.step q true ≠ 4 →
      (nestTransducer.step q true).1 + 1 = q.1 := by decide
  induction k with
  | zero => simp [nestTransducer]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.count_append,
      List.count_append, Computability.UniformTransducer.stateAt_succ]
    have hne4 := stateAt_dSeq_ne_four k; have hnext4 := stateAt_dSeq_ne_four (k + 1)
    rw [Computability.UniformTransducer.stateAt_succ] at hnext4
    cases hdk : dSeq k <;> rw [hdk] at hnext4
    · have := hfalse _ hne4 hnext4; simp; omega
    · have := htrue _ hne4 (fun h0 ↦ hnext4 (h0 ▸ rfl)) hnext4; simp; omega

private theorem stateAt_dSeq_two_mul_four_pow_eq_zero (n : ℕ) :
    nestTransducer.stateAt dSeq (2 * 4 ^ n) = 0 := by
  have h1 : 1 ≤ 2 * 4 ^ n := by have := Nat.one_le_pow n 4 (by decide); omega
  rw [← Nat.sub_add_cancel h1]
  exact (nestTransducer_transduce_dSeq_eq_zero_iff (2 * 4 ^ n - 1)).mpr ⟨n, rfl⟩

private theorem count_take_ySeq (n j : ℕ) (hj : j ≤ 6 * 4 ^ n) :
    ((ySeq n).take j).count true ≤ ((ySeq n).take j).count false ∧
      ((ySeq n).take j).count false - ((ySeq n).take j).count true =
        (nestTransducer.stateAt dSeq (2 * 4 ^ n + j)).1 := by
  have hpref : (List.range (2 * 4 ^ n + j)).map dSeq =
      (List.range (2 * 4 ^ n)).map dSeq ++ (ySeq n).take j := by
    rw [List.range_add, List.map_append]; congr 1
    rw [← dSeq_slice_ySeq n, ← List.map_take, List.take_range, Nat.min_eq_left hj, List.map_map]
    rfl
  have hbal : ((List.range (2 * 4 ^ n)).map dSeq).count true =
      ((List.range (2 * 4 ^ n)).map dSeq).count false := by
    have h0 := count_dSeq_prefix_eq_stateAt (2 * 4 ^ n)
    rw [stateAt_dSeq_two_mul_four_pow_eq_zero] at h0; omega
  have hsum := count_dSeq_prefix_eq_stateAt (2 * 4 ^ n + j)
  rw [hpref, List.count_append, List.count_append, hbal] at hsum; omega

private theorem count_ySeq_eq (n : ℕ) : (ySeq n).count false = (ySeq n).count true := by
  have hfull := count_take_ySeq n (6 * 4 ^ n) le_rfl
  rw [List.take_of_length_le (by rw [length_ySeq]),
    show 2 * 4 ^ n + 6 * 4 ^ n = 2 * 4 ^ (n + 1) by rw [pow_succ]; ring,
    stateAt_dSeq_two_mul_four_pow_eq_zero] at hfull; omega

private theorem count_take_ySeq_le (n i : ℕ) :
    ((ySeq n).take i).count true ≤ ((ySeq n).take i).count false := by
  by_cases hi : i ≤ 6 * 4 ^ n; · exact (count_take_ySeq n i hi).1
  · rw [List.take_of_length_le (by rw [length_ySeq]; omega), count_ySeq_eq]

/-- Every `ySeq n` represents a valid `DyckWord` under `0 ↦ U`, `1 ↦ D`. -/
theorem isValidDyckBits_ySeq (n : ℕ) : IsValidDyckBits (ySeq n) :=
  (isValidDyckBits_iff_counts (ySeq n)).mpr ⟨count_ySeq_eq n, count_take_ySeq_le n⟩

/-- Canonical `DyckWord` realization of `ySeq n` under `0 ↦ U`, `1 ↦ D`. -/
def yDyckWord (n : ℕ) : DyckWord where
  toList := toDyckSteps (ySeq n)
  count_U_eq_count_D := by rw [count_U_toDyckSteps, count_D_toDyckSteps]; exact count_ySeq_eq n
  count_D_le_count_U i := by
    rw [toDyckSteps, ← List.map_take, ← toDyckSteps_def, count_D_toDyckSteps, count_U_toDyckSteps]
    exact count_take_ySeq_le n i
/-- Underlying `DyckStep` list of `yDyckWord n`. -/
theorem toList_yDyckWord (n : ℕ) : (yDyckWord n).toList = toDyckSteps (ySeq n) := rfl

private theorem height_yDyckWord_eq (n j : ℕ) (hj : j ≤ 6 * 4 ^ n) :
    (yDyckWord n).height j = (nestTransducer.stateAt dSeq (2 * 4 ^ n + j)).1 := by
  rw [DyckWord.height_def, toList_yDyckWord, toDyckSteps, ← List.map_take, ← toDyckSteps_def,
    count_U_toDyckSteps, count_D_toDyckSteps]; exact (count_take_ySeq n j hj).2

/-- Every `yDyckWord n` (`n ≥ 0`) is height-bounded by `3`. -/
theorem heightBounded_three_yDyckWord (n : ℕ) : (yDyckWord n).HeightBounded 3 := by
  rw [DyckWord.heightBounded_iff_le_length]; intro k hk
  have hk' : k ≤ 6 * 4 ^ n := by simpa [toList_yDyckWord] using hk
  rw [height_yDyckWord_eq n k hk']; have := stateAt_dSeq_ne_four (2 * 4 ^ n + k); omega

/-- For `n ≥ 1`, `yDyckWord n` is not height-bounded by `2`. -/
theorem not_heightBounded_two_yDyckWord {n : ℕ} (hn : 1 ≤ n) :
    ¬ (yDyckWord n).HeightBounded 2 := by
  intro hbd; have hpow : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  have hle := hbd (4 ^ n + 1)
  rw [height_yDyckWord_eq n (4 ^ n + 1) (by omega),
    show 2 * 4 ^ n + (4 ^ n + 1) = 3 * 4 ^ n + 1 by omega] at hle
  have hst : nestTransducer.stateAt dSeq (3 * 4 ^ n + 1) = 3 := by
    change nestTransducer.transduce dSeq (3 * 4 ^ n) = 3
    rw [nestTransducer_transduce_dSeq_eq_dnSeq]; exact dnSeq_three_mul_four_pow n hn
  rw [hst] at hle; omega

/-- For every `n ≥ 1`, `yDyckWord n` has exact nesting level `3`. -/
theorem nestingLevel_yDyckWord (n : ℕ) (hn : 1 ≤ n) : nestingLevel (yDyckWord n) = 3 :=
  (nestingLevel_eq_iff (yDyckWord n) 3).mpr
    ⟨heightBounded_three_yDyckWord n, Or.inr (not_heightBounded_two_yDyckWord hn)⟩

/-- Base case `yDyckWord 0` (`001011`) has exact nesting level `2`. -/
theorem nestingLevel_yDyckWord_zero : nestingLevel (yDyckWord 0) = 2 := by
  rw [nestingLevel_eq_iff]; refine ⟨?_, Or.inr ?_⟩
  · rw [DyckWord.heightBounded_iff_le_length]; intro k hk
    have hk6 : k ≤ 6 := by simpa [toList_yDyckWord] using hk
    interval_cases k <;> simp [DyckWord.height_def, toList_yDyckWord, ySeq_zero, toDyckSteps]
  · intro h1; have h2 := h1 2
    simp [DyckWord.height_def, toList_yDyckWord, ySeq_zero, toDyckSteps] at h2

/-! ### 7. Bundled Main Theorem -/

/-- Every `ySeq n` is an overlap-free balanced Dyck word (under `0 ↦ U`, `1 ↦ D`), and for
every `n ≥ 1`, its nesting level equals `3`. -/
theorem overlapFree_dyck_word_theorem :
    (∀ n : ℕ, List.IsOverlapFreeWord (ySeq n) ∧ IsValidDyckBits (ySeq n)) ∧
      (∀ n : ℕ, 1 ≤ n → nestingLevel (yDyckWord n) = 3) :=
  ⟨fun n ↦ ⟨isOverlapFreeWord_ySeq n, isValidDyckBits_ySeq n⟩,
    fun n hn ↦ nestingLevel_yDyckWord n hn⟩

end Papers.arxiv_2303_15203
