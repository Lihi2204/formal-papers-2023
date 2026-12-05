module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Weight Theory for Minimisation of Genus-2 2-Coverings

Formalization of the six-index pair weight encoding, valuation exponent bounds, weight dominance,
and weight equivalence from Tom Fisher and Mengzhen Liu, *Minimisation of 2-coverings of genus 2
Jacobians* (`arXiv:2309.06220`, Section 4).

## Main declarations

- **Six-index weight map and bounds** (`sec:weights`):
  - `Papers.«arxiv-2309.06220».pairIdx`, `Papers.«arxiv-2309.06220».unorderedPairIdx`,
    `Papers.«arxiv-2309.06220».pairPerm`, `Papers.«arxiv-2309.06220».pairWeight`,
    `Papers.«arxiv-2309.06220».weightExp`, `Papers.«arxiv-2309.06220».weightBound`
  - `Papers.«arxiv-2309.06220».weightBound_add_const`,
    `Papers.«arxiv-2309.06220».weightBound_neg_dual`,
    `Papers.«arxiv-2309.06220».weightBound_comp_perm`
- **Weight dominance and equivalence** (`def:dom`, `\eqref{wt:ineq}`):
  - `Papers.«arxiv-2309.06220».WeightDominates`,
    `Papers.«arxiv-2309.06220».weightDominates_iff_pairs`,
    `Papers.«arxiv-2309.06220».WeightDominates.refl`,
    `Papers.«arxiv-2309.06220».WeightDominates.trans`
  - `Papers.«arxiv-2309.06220».WeightEquiv`,
    `Papers.«arxiv-2309.06220».WeightEquiv.refl`,
    `Papers.«arxiv-2309.06220».WeightEquiv.symm`,
    `Papers.«arxiv-2309.06220».WeightEquiv.trans`,
    `Papers.«arxiv-2309.06220».weightBound_of_weightEquiv`

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 4 (`\label{sec:weights}`, lines 531–564):
  - Pair weights & exponent bounds: `pairIdx`, `pairPerm`, `pairWeight`, `weightExp`, `weightBound`.
  - `\label{def:dom}`, `\eqref{wt:ineq}` (lines 544–557): `WeightDominates`,
    `weightDominates_iff_pairs`, `WeightDominates.refl`, `WeightDominates.trans`, `WeightEquiv`,
    `weightBound_of_weightEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2309_06220

/-! ### 1. Six-Index Weight Map and Bounds -/

/-- Canonical ordering of the six unordered pairs $(i, j)$ with $0 \le i < j < 4$:
$(0,1), (0,2), (1,2), (0,3), (1,3), (2,3)$. -/
def pairIdx : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)]

/-- Definitional equation for `pairIdx`. -/
theorem pairIdx_def :
    pairIdx = ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3)] :=
  rfl

@[simp, grind =] theorem pairIdx_zero : pairIdx 0 = (0, 1) := rfl
@[simp, grind =] theorem pairIdx_one : pairIdx 1 = (0, 2) := rfl
@[simp, grind =] theorem pairIdx_two : pairIdx 2 = (1, 2) := rfl
@[simp, grind =] theorem pairIdx_three : pairIdx 3 = (0, 3) := rfl
@[simp, grind =] theorem pairIdx_four : pairIdx 4 = (1, 3) := rfl
@[simp, grind =] theorem pairIdx_five : pairIdx 5 = (2, 3) := rfl

/-- Each pair produced by `pairIdx` is strictly increasing. -/
theorem pairIdx_fst_lt_snd (i : Fin 6) : (pairIdx i).1 < (pairIdx i).2 := by
  fin_cases i <;> decide

/-- `pairIdx` is injective. -/
theorem pairIdx_injective : Function.Injective pairIdx := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pairIdx]

/-- Every strictly increasing pair in `Fin 4` is the image of a unique `Fin 6` index. -/
theorem exists_pairIdx_eq {a b : Fin 4} (hab : a < b) : ∃ i : Fin 6, pairIdx i = (a, b) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd hab (by decide)
    | exact ⟨0, rfl⟩
    | exact ⟨1, rfl⟩
    | exact ⟨2, rfl⟩
    | exact ⟨3, rfl⟩
    | exact ⟨4, rfl⟩
    | exact ⟨5, rfl⟩

/-- Map an unordered pair of distinct elements in `Fin 4` to its index in `Fin 6`
(returning `0` on the diagonal). -/
def unorderedPairIdx (a b : Fin 4) : Fin 6 :=
  match a, b with
  | 0, 1 | 1, 0 => 0
  | 0, 2 | 2, 0 => 1
  | 1, 2 | 2, 1 => 2
  | 0, 3 | 3, 0 => 3
  | 1, 3 | 3, 1 => 4
  | 2, 3 | 3, 2 => 5
  | _, _ => 0

/-- Definitional equation for `unorderedPairIdx`. -/
theorem unorderedPairIdx_def (a b : Fin 4) :
    unorderedPairIdx a b =
      match a, b with
      | 0, 1 | 1, 0 => 0
      | 0, 2 | 2, 0 => 1
      | 1, 2 | 2, 1 => 2
      | 0, 3 | 3, 0 => 3
      | 1, 3 | 3, 1 => 4
      | 2, 3 | 3, 2 => 5
      | _, _ => 0 :=
  rfl

private lemma unorderedPairIdx_symm (a b : Fin 4) :
    unorderedPairIdx a b = unorderedPairIdx b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma unorderedPairIdx_pairIdx (i : Fin 6) :
    unorderedPairIdx (pairIdx i).1 (pairIdx i).2 = i := by
  fin_cases i <;> rfl

private lemma unorderedPairIdx_eq_iff {a b : Fin 4} (hab : a ≠ b) (i : Fin 6) :
    unorderedPairIdx a b = i ↔
      (a = (pairIdx i).1 ∧ b = (pairIdx i).2) ∨ (a = (pairIdx i).2 ∧ b = (pairIdx i).1) := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (fin_cases i <;> decide)

/-- Induced permutation on the six pair coordinates `Fin 6` from a permutation of `Fin 4`. -/
def pairPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) where
  toFun i := unorderedPairIdx (σ (pairIdx i).1) (σ (pairIdx i).2)
  invFun i := unorderedPairIdx (σ.symm (pairIdx i).1) (σ.symm (pairIdx i).2)
  left_inv i := by
    have hne : (pairIdx i).1 ≠ (pairIdx i).2 := Fin.ne_of_lt (pairIdx_fst_lt_snd i)
    have hσne : σ (pairIdx i).1 ≠ σ (pairIdx i).2 := σ.injective.ne hne
    set j := unorderedPairIdx (σ (pairIdx i).1) (σ (pairIdx i).2)
    have hj : (σ (pairIdx i).1 = (pairIdx j).1 ∧ σ (pairIdx i).2 = (pairIdx j).2) ∨
        (σ (pairIdx i).1 = (pairIdx j).2 ∧ σ (pairIdx i).2 = (pairIdx j).1) :=
      (unorderedPairIdx_eq_iff hσne j).mp rfl
    change unorderedPairIdx (σ.symm (pairIdx j).1) (σ.symm (pairIdx j).2) = i
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, σ.symm_apply_apply, σ.symm_apply_apply, unorderedPairIdx_pairIdx]
    · rw [← h1, ← h2, σ.symm_apply_apply, σ.symm_apply_apply,
        unorderedPairIdx_symm, unorderedPairIdx_pairIdx]
  right_inv i := by
    have hne : (pairIdx i).1 ≠ (pairIdx i).2 := Fin.ne_of_lt (pairIdx_fst_lt_snd i)
    have hσne : σ.symm (pairIdx i).1 ≠ σ.symm (pairIdx i).2 := σ.symm.injective.ne hne
    set j := unorderedPairIdx (σ.symm (pairIdx i).1) (σ.symm (pairIdx i).2)
    have hj : (σ.symm (pairIdx i).1 = (pairIdx j).1 ∧ σ.symm (pairIdx i).2 = (pairIdx j).2) ∨
        (σ.symm (pairIdx i).1 = (pairIdx j).2 ∧ σ.symm (pairIdx i).2 = (pairIdx j).1) :=
      (unorderedPairIdx_eq_iff hσne j).mp rfl
    change unorderedPairIdx (σ (pairIdx j).1) (σ (pairIdx j).2) = i
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, σ.apply_symm_apply, σ.apply_symm_apply, unorderedPairIdx_pairIdx]
    · rw [← h1, ← h2, σ.apply_symm_apply, σ.apply_symm_apply,
        unorderedPairIdx_symm, unorderedPairIdx_pairIdx]

@[simp, grind =] theorem pairPerm_apply (σ : Equiv.Perm (Fin 4)) (i : Fin 6) :
    pairPerm σ i = unorderedPairIdx (σ (pairIdx i).1) (σ (pairIdx i).2) :=
  rfl

/-- Sum of the two weight entries indexed by `pairIdx i`. -/
def pairWeight (w : Fin 4 → ℤ) (i : Fin 6) : ℤ :=
  w (pairIdx i).1 + w (pairIdx i).2

/-- Definitional equation for `pairWeight`. -/
theorem pairWeight_def (w : Fin 4 → ℤ) (i : Fin 6) :
    pairWeight w i = w (pairIdx i).1 + w (pairIdx i).2 :=
  rfl

@[simp, grind =] theorem pairWeight_zero (i : Fin 6) : pairWeight 0 i = 0 := by
  simp [pairWeight]

@[simp, grind =] theorem pairWeight_neg (w : Fin 4 → ℤ) (i : Fin 6) :
    pairWeight (-w) i = -pairWeight w i := by
  simp [pairWeight, add_comm]

@[simp, grind =] theorem pairWeight_add (w₁ w₂ : Fin 4 → ℤ) (i : Fin 6) :
    pairWeight (w₁ + w₂) i = pairWeight w₁ i + pairWeight w₂ i := by
  simp only [pairWeight, Pi.add_apply]; omega

@[simp, grind =] theorem pairWeight_sub (w₁ w₂ : Fin 4 → ℤ) (i : Fin 6) :
    pairWeight (w₁ - w₂) i = pairWeight w₁ i - pairWeight w₂ i := by
  simp only [pairWeight, Pi.sub_apply]; omega

@[simp] theorem pairWeight_add_const (w : Fin 4 → ℤ) (c : ℤ) (i : Fin 6) :
    pairWeight (fun k ↦ w k + c) i = pairWeight w i + 2 * c := by
  simp only [pairWeight]; omega

/-- Complementary pair weights at `i` and `Fin.rev i` sum to the total weight. -/
theorem pairWeight_add_rev (w : Fin 4 → ℤ) (i : Fin 6) :
    pairWeight w i + pairWeight w (Fin.rev i) = ∑ a : Fin 4, w a := by
  rw [Fin.sum_univ_four]
  fin_cases i <;> simp [pairWeight] <;> omega

/-- Pair weights transform under `Fin 4` permutations via `pairPerm`. -/
@[simp, grind =] theorem pairWeight_comp_perm (w : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4))
    (i : Fin 6) :
    pairWeight (w ∘ σ) i = pairWeight w (pairPerm σ i) := by
  have hne : (pairIdx i).1 ≠ (pairIdx i).2 := Fin.ne_of_lt (pairIdx_fst_lt_snd i)
  have hσne : σ (pairIdx i).1 ≠ σ (pairIdx i).2 := σ.injective.ne hne
  have hj : (σ (pairIdx i).1 = (pairIdx (pairPerm σ i)).1 ∧
        σ (pairIdx i).2 = (pairIdx (pairPerm σ i)).2) ∨
      (σ (pairIdx i).1 = (pairIdx (pairPerm σ i)).2 ∧
        σ (pairIdx i).2 = (pairIdx (pairPerm σ i)).1) :=
    (unorderedPairIdx_eq_iff hσne (pairPerm σ i)).mp (pairPerm_apply σ i).symm
  rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [pairWeight, Function.comp_apply, h1, h2]
  · simp only [pairWeight, Function.comp_apply, h1, h2, add_comm]

/-- Signed valuation exponent $1 + \sum_{a=0}^3 w_a - w_{i_1} - w_{i_2} - w_{j_1} - w_{j_2}$
for weight `w` at quadratic-form coordinates `(i, j)`. -/
def weightExp (w : Fin 4 → ℤ) (i j : Fin 6) : ℤ :=
  1 + (∑ a : Fin 4, w a) - pairWeight w i - pairWeight w j

/-- Definitional equation for `weightExp`. -/
theorem weightExp_def (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightExp w i j = 1 + (∑ a : Fin 4, w a) - pairWeight w i - pairWeight w j :=
  rfl

/-- `weightExp` is symmetric in `i` and `j`. -/
theorem weightExp_symm (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightExp w i j = weightExp w j i := by
  simp only [weightExp]; omega

@[simp, grind =] theorem weightExp_zero (i j : Fin 6) : weightExp 0 i j = 1 := by
  simp [weightExp]

/-- Adding a constant `c` to every entry of `w` leaves `weightExp` unchanged. -/
@[simp] theorem weightExp_add_const (w : Fin 4 → ℤ) (c : ℤ) (i j : Fin 6) :
    weightExp (fun k ↦ w k + c) i j = weightExp w i j := by
  simp only [weightExp, pairWeight_add_const, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]
  omega

/-- Negating `w` reverses the pair indices `i, j` in `weightExp`. -/
@[simp, grind =] theorem weightExp_neg_dual (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightExp (-w) i j = weightExp w (Fin.rev i) (Fin.rev j) := by
  have hi := pairWeight_add_rev w i
  have hj := pairWeight_add_rev w j
  simp only [weightExp, Pi.neg_apply, Finset.sum_neg_distrib, pairWeight_neg]
  omega

/-- Permuting `w` by `σ` permutes the indices of `weightExp` by `pairPerm σ`. -/
@[simp, grind =] theorem weightExp_comp_perm (w : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 6) :
    weightExp (w ∘ σ) i j = weightExp w (pairPerm σ i) (pairPerm σ j) := by
  simp only [weightExp, pairWeight_comp_perm, Function.comp_apply]
  rw [Equiv.sum_comp σ w]

/-- Additive law for `weightExp` under weight addition. -/
theorem weightExp_add (w₁ w₂ : Fin 4 → ℤ) (i j : Fin 6) :
    weightExp (w₁ + w₂) i j = weightExp w₁ i j + weightExp w₂ i j - 1 := by
  simp only [weightExp, Pi.add_apply, Finset.sum_add_distrib, pairWeight_add]; omega

/-- Additive law for `weightExp` under weight subtraction. -/
theorem weightExp_sub (w₁ w₂ : Fin 4 → ℤ) (i j : Fin 6) :
    weightExp (w₁ - w₂) i j = weightExp w₁ i j - weightExp w₂ i j + 1 := by
  simp only [weightExp, Pi.sub_apply, Finset.sum_sub_distrib, pairWeight_sub]; omega

/-- Required valuation lower bound $\max(\text{weightExp } w\ i\ j, 0)$ on entry `(i, j)` of an
integral quadratic form for weight `w` to be admissible. -/
def weightBound (w : Fin 4 → ℤ) (i j : Fin 6) : ℤ :=
  max (weightExp w i j) 0

/-- Definitional equation for `weightBound`. -/
theorem weightBound_def (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightBound w i j = max (weightExp w i j) 0 :=
  rfl

/-- `weightBound` is always nonnegative. -/
theorem weightBound_nonneg (w : Fin 4 → ℤ) (i j : Fin 6) : 0 ≤ weightBound w i j :=
  le_max_right _ _

/-- `weightBound` is symmetric in `i` and `j`. -/
theorem weightBound_symm (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightBound w i j = weightBound w j i := by
  simp only [weightBound, weightExp_symm]

@[simp, grind =] theorem weightBound_zero (i j : Fin 6) : weightBound 0 i j = 1 := by
  simp [weightBound]

/-- Adding a constant to all four entries of `w` leaves `weightBound` unchanged. -/
@[simp] theorem weightBound_add_const (w : Fin 4 → ℤ) (c : ℤ) (i j : Fin 6) :
    weightBound (fun k ↦ w k + c) i j = weightBound w i j := by
  simp only [weightBound, weightExp_add_const]

/-- Negating `w` reverses the pair indices `i, j` in `weightBound`. -/
@[simp, grind =] theorem weightBound_neg_dual (w : Fin 4 → ℤ) (i j : Fin 6) :
    weightBound (-w) i j = weightBound w (Fin.rev i) (Fin.rev j) := by
  simp only [weightBound, weightExp_neg_dual]

/-- Permuting `w` by `σ` permutes the indices of `weightBound` by `pairPerm σ`. -/
@[simp, grind =] theorem weightBound_comp_perm (w : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 6) :
    weightBound (w ∘ σ) i j = weightBound w (pairPerm σ i) (pairPerm σ j) := by
  simp only [weightBound, weightExp_comp_perm]

/-! ### 2. Weight Dominance and Weight Equivalence -/

/-- Weight `w` dominates `w'` if every required valuation lower bound for `w'` is at most the
corresponding lower bound for `w`. -/
def WeightDominates (w w' : Fin 4 → ℤ) : Prop :=
  ∀ i j : Fin 6, weightBound w' i j ≤ weightBound w i j

/-- Definitional characterization of `WeightDominates`. -/
theorem weightDominates_def (w w' : Fin 4 → ℤ) :
    WeightDominates w w' ↔ ∀ i j : Fin 6, weightBound w' i j ≤ weightBound w i j :=
  Iff.rfl

/-- Equivalence between `WeightDominates` on six-index pairs and the explicit inequality over
strictly increasing index pairs `i < j` and `k < l` in `Fin 4`. -/
theorem weightDominates_iff_pairs (w w' : Fin 4 → ℤ) :
    WeightDominates w w' ↔
      ∀ i j k l : Fin 4, i < j → k < l →
        max (1 + w' 0 + w' 1 + w' 2 + w' 3 - w' i - w' j - w' k - w' l) 0 ≤
          max (1 + w 0 + w 1 + w 2 + w 3 - w i - w j - w k - w l) 0 := by
  have hsum : ∀ u : Fin 4 → ℤ,
      1 + (∑ a : Fin 4, u a) = 1 + u 0 + u 1 + u 2 + u 3 := fun u ↦ by
    rw [Fin.sum_univ_four]; omega
  constructor
  · intro hdom i j k l hij hkl
    rcases exists_pairIdx_eq hij with ⟨p, hp⟩
    rcases exists_pairIdx_eq hkl with ⟨q, hq⟩
    have h := hdom p q
    simp only [weightBound, weightExp, pairWeight, hp, hq] at h
    rw [hsum w', hsum w] at h
    convert h using 2 <;> omega
  · intro hpairs p q
    have h := hpairs (pairIdx p).1 (pairIdx p).2 (pairIdx q).1 (pairIdx q).2
      (pairIdx_fst_lt_snd p) (pairIdx_fst_lt_snd q)
    simp only [weightBound, weightExp, pairWeight]
    rw [hsum w', hsum w]
    convert h using 2 <;> omega

/-- Weight dominance is reflexive. -/
@[refl]
theorem WeightDominates.refl (w : Fin 4 → ℤ) : WeightDominates w w :=
  fun _ _ ↦ le_rfl

/-- Weight dominance is transitive. -/
theorem WeightDominates.trans {w₁ w₂ w₃ : Fin 4 → ℤ} (h₁₂ : WeightDominates w₁ w₂)
    (h₂₃ : WeightDominates w₂ w₃) : WeightDominates w₁ w₃ :=
  fun i j ↦ (h₂₃ i j).trans (h₁₂ i j)

@[simp] theorem weightDominates_add_const_left (w w' : Fin 4 → ℤ) (c : ℤ) :
    WeightDominates (fun k ↦ w k + c) w' ↔ WeightDominates w w' := by
  simp [WeightDominates]

@[simp] theorem weightDominates_add_const_right (w w' : Fin 4 → ℤ) (c : ℤ) :
    WeightDominates w (fun k ↦ w' k + c) ↔ WeightDominates w w' := by
  simp [WeightDominates]

@[simp] theorem weightDominates_neg_iff (w w' : Fin 4 → ℤ) :
    WeightDominates (-w) (-w') ↔ WeightDominates w w' := by
  constructor
  · intro h i j
    have hij := h (Fin.rev i) (Fin.rev j)
    rw [weightBound_neg_dual, weightBound_neg_dual, Fin.rev_rev, Fin.rev_rev] at hij
    exact hij
  · intro h i j
    simpa only [weightBound_neg_dual] using h (Fin.rev i) (Fin.rev j)

@[simp] theorem weightDominates_comp_perm_iff (w w' : Fin 4 → ℤ) (σ : Equiv.Perm (Fin 4)) :
    WeightDominates (w ∘ σ) (w' ∘ σ) ↔ WeightDominates w w' := by
  constructor
  · intro h i j
    have hij := h ((pairPerm σ).symm i) ((pairPerm σ).symm j)
    simpa only [weightBound_comp_perm, Equiv.apply_symm_apply] using hij
  · intro h i j
    simpa only [weightBound_comp_perm] using h (pairPerm σ i) (pairPerm σ j)

/-- Two weights `w₁` and `w₂` are equivalent if `w₂` is obtained from `w₁` by permuting the four
entries and adding a constant integer to all entries. -/
def WeightEquiv (w₁ w₂ : Fin 4 → ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (c : ℤ), ∀ i, w₁ (σ i) + c = w₂ i

/-- Definitional characterization of `WeightEquiv`. -/
theorem weightEquiv_def (w₁ w₂ : Fin 4 → ℤ) :
    WeightEquiv w₁ w₂ ↔ ∃ (σ : Equiv.Perm (Fin 4)) (c : ℤ), ∀ i, w₁ (σ i) + c = w₂ i :=
  Iff.rfl

/-- `WeightEquiv` is reflexive. -/
@[refl]
theorem WeightEquiv.refl (w : Fin 4 → ℤ) : WeightEquiv w w :=
  ⟨Equiv.refl (Fin 4), 0, fun i ↦ by simp⟩

/-- `WeightEquiv` is symmetric. -/
theorem WeightEquiv.symm {w₁ w₂ : Fin 4 → ℤ} (h : WeightEquiv w₁ w₂) : WeightEquiv w₂ w₁ := by
  rcases h with ⟨σ, c, hσ⟩
  refine ⟨σ.symm, -c, fun i ↦ ?_⟩
  have hi := hσ (σ.symm i)
  rw [σ.apply_symm_apply] at hi
  omega

/-- `WeightEquiv` is transitive. -/
theorem WeightEquiv.trans {w₁ w₂ w₃ : Fin 4 → ℤ} (h₁₂ : WeightEquiv w₁ w₂)
    (h₂₃ : WeightEquiv w₂ w₃) : WeightEquiv w₁ w₃ := by
  rcases h₁₂ with ⟨σ₁, c₁, h1⟩
  rcases h₂₃ with ⟨σ₂, c₂, h2⟩
  refine ⟨σ₂.trans σ₁, c₁ + c₂, fun i ↦ ?_⟩
  have h1' := h1 (σ₂ i)
  have h2' := h2 i
  simp only [Equiv.trans_apply]
  omega

/-- `WeightEquiv` is preserved by negation. -/
theorem WeightEquiv.neg {w₁ w₂ : Fin 4 → ℤ} (h : WeightEquiv w₁ w₂) : WeightEquiv (-w₁) (-w₂) := by
  rcases h with ⟨σ, c, hσ⟩
  refine ⟨σ, -c, fun i ↦ ?_⟩
  have hi := hσ i
  simp only [Pi.neg_apply]
  omega

/-- Equivalent weights have the same `weightBound` entries up to the induced permutation on
`Fin 6`. -/
theorem weightBound_of_weightEquiv {w₁ w₂ : Fin 4 → ℤ} (h : WeightEquiv w₁ w₂) :
    ∃ τ : Equiv.Perm (Fin 6), ∀ i j : Fin 6, weightBound w₂ i j = weightBound w₁ (τ i) (τ j) := by
  rcases h with ⟨σ, c, hσ⟩
  refine ⟨pairPerm σ, fun i j ↦ ?_⟩
  have hw₂ : w₂ = fun k ↦ (w₁ ∘ σ) k + c := funext fun k ↦ (hσ k).symm
  rw [hw₂, weightBound_add_const, weightBound_comp_perm]

end Papers.arxiv_2309_06220
