module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Rowshan, Jinhong Yuan, "Segmented
   GRAND: Complexity Reduction through Sub-Pattern Combination", arXiv:2305.14892 (v2),
   https://arxiv.org/abs/2305.14892. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14892.Prelims

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Segmented GRAND: Error Sub-Patterns and Constrained Search Space

Formalizes Sections IV and IX of *Segmented GRAND: Complexity Reduction through Sub-Pattern
Combination* (`arXiv:2305.14892v2`, `main_final_arxiv.tex`) under standard Lean axioms: code
segmentation via row supports and complements, error sub-patterns, syndrome parity characterization
(Eq. (17)), invariance of the checked linear code under invertible row operations, Example 2 and
nested-row segmentation constructions, bitonic sorter stage count (Eq. (18)), and the constrained
search space size (Lemma 1, Eqs. (19)–(20)).

## Main declarations
- `rowSupport`, `errorSubpattern`, `complementSegment`, `mulVec_eq_card_errorSubpattern`,
  `syndrome_eq_one_iff_odd`, `syndrome_eq_zero_iff_even`, `complement_parity_unconstrained`
- `isParityCheckMatrix_mul_of_isUnit`, `addRow`, `addRow_mulVec_eq`, `exH1SubsetH2`,
  `exH1SubsetH2_syndrome_erratum`, `exH1SubsetH2_complement_unconstrained`,
  `exH1SubsetH2_linearCode`
- `nestedTwoRow_segmentation`, `nestedThreeRow_segmentation`,
  `ebch128_literal_h2_eq_one_impossible`, `ebch128_and_pac64_joint_witness`
- `bitonicStages`, `bitonicStages_eq`, `bitonicStages_examples`, `bitonicStages_mono`,
  `sum_choose_parity`, `constrainedSearchSpace`, `constrainedSearchSpace_card_single`,
  `constrainedSearchSpace_card`, `rowSupport_nonempty_of_linearIndependent`

## Source correspondence
- Sections IV and IX (`main_final_arxiv.tex`): Eq. (17), Example 2, Eq. (18), Lemma 1, Eqs.
  (19)–(20), Figs. 1–2. Lemma 1 tacitly requires each selected row support to be nonempty
  (`rowSupport_nonempty_of_linearIndependent`).

## Formalization notes
- Example 2 (Section IV): `h'_{j_3} = h_{j_3} + h_{j_2}` gives `s'_{j_3} = 1` (odd), not `0`
  (even).
- eBCH(128, 106) (Section IX): `supp(h_2) ⊂ supp(h_1)` with `|h_1|/2 = |h_2| = 64` has
  `h_1 = 1` rather than `h_2 = 1` (`ebch128_literal_h2_eq_one_impossible`).
-/

public section

namespace Papers.arxiv_2305_14892

open Matrix TauCeti

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [(left; rfl); (right; rfl)]

private lemma zmod_two_eq_zero_iff_even (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.even_iff]

private lemma zmod_two_eq_one_iff_odd (k : ℕ) : (k : ZMod 2) = 1 ↔ Odd k := by
  rw [← Nat.not_even_iff_odd, ← zmod_two_eq_zero_iff_even]
  rcases zmod_two_eq_zero_or_one (k : ZMod 2) with h | h <;> simp [h]

/-! ### Segments, Error Sub-Patterns, and Syndrome Parity -/

/-- Support of row `j` of a binary matrix `H` as a subset of coordinate indices `Fin n`. -/
def rowSupport {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin m) : Finset (Fin n) :=
  supportFinset (H j)
/-- Definitional unfolding of `rowSupport`. -/
theorem rowSupport_def {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (j : Fin m) :
    rowSupport H j = supportFinset (H j) := by rw [rowSupport]
/-- An index `i` lies in `rowSupport H j` iff entry `H j i` is nonzero. -/
@[simp]
theorem mem_rowSupport {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)} {j : Fin m} {i : Fin n} :
    i ∈ rowSupport H j ↔ H j i ≠ 0 := by rw [rowSupport, mem_supportFinset]

/-- Error sub-pattern `S ∩ supp(e)` of a binary error vector `e` restricted to a segment `S`. -/
def errorSubpattern {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ZMod 2) : Finset (Fin n) :=
  S ∩ supportFinset e
/-- Definitional unfolding of `errorSubpattern`. -/
theorem errorSubpattern_def {n : ℕ} (S : Finset (Fin n)) (e : Fin n → ZMod 2) :
    errorSubpattern S e = S ∩ supportFinset e := by rw [errorSubpattern]
/-- An index `i` lies in `errorSubpattern S e` iff `i ∈ S` and `e i ≠ 0`. -/
@[simp]
theorem mem_errorSubpattern {n : ℕ} {S : Finset (Fin n)} {e : Fin n → ZMod 2} {i : Fin n} :
    i ∈ errorSubpattern S e ↔ i ∈ S ∧ e i ≠ 0 := by simp [errorSubpattern, mem_supportFinset]

/-- Complement segment `Finset.univ \ S` of coordinates outside `S`. -/
def complementSegment {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) := Finset.univ \ S
/-- Definitional unfolding of `complementSegment`. -/
theorem complementSegment_def {n : ℕ} (S : Finset (Fin n)) :
    complementSegment S = Finset.univ \ S := by rw [complementSegment]
/-- An index `i` lies in `complementSegment S` iff `i ∉ S`. -/
@[simp]
theorem mem_complementSegment {n : ℕ} {S : Finset (Fin n)} {i : Fin n} :
    i ∈ complementSegment S ↔ i ∉ S := by simp [complementSegment]

/-- Syndrome entry `(H *ᵥ e) j` equals the mod-2 cardinality of the error sub-pattern on
`rowSupport H j`. -/
theorem mulVec_eq_card_errorSubpattern {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin m) (e : Fin n → ZMod 2) :
    (H *ᵥ e) j = ((errorSubpattern (rowSupport H j) e).card : ZMod 2) := by
  change (H j) ⬝ᵥ e = _; rw [TauCeti.dotProduct_eq_card_support_inter]
  congr 2; ext i; simp [mem_errorSubpattern, mem_rowSupport]

/-- Syndrome entry `(H *ᵥ e) j` equals `1` iff the error sub-pattern on `rowSupport H j` has
odd weight. -/
theorem syndrome_eq_one_iff_odd {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin m) (e : Fin n → ZMod 2) :
    (H *ᵥ e) j = 1 ↔ Odd (errorSubpattern (rowSupport H j) e).card := by
  rw [mulVec_eq_card_errorSubpattern, zmod_two_eq_one_iff_odd]

/-- Syndrome entry `(H *ᵥ e) j` equals `0` iff the error sub-pattern on `rowSupport H j` has
even weight. -/
theorem syndrome_eq_zero_iff_even {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin m) (e : Fin n → ZMod 2) :
    (H *ᵥ e) j = 0 ↔ Even (errorSubpattern (rowSupport H j) e).card := by
  rw [mulVec_eq_card_errorSubpattern, zmod_two_eq_zero_iff_even]

/-- Flipping a bit in `complementSegment (rowSupport H j)` preserves the syndrome component
`(H *ᵥ e) j` while inverting the parity of the error sub-pattern on the complement segment. -/
theorem complement_parity_unconstrained {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin m) (e : Fin n → ZMod 2) {i : Fin n}
    (hi : i ∈ complementSegment (rowSupport H j)) :
    (H *ᵥ (e + Pi.single i 1)) j = (H *ᵥ e) j ∧
      (Even (errorSubpattern (complementSegment (rowSupport H j)) (e + Pi.single i 1)).card ↔
        Odd (errorSubpattern (complementSegment (rowSupport H j)) e).card) := by
  have hi0 : H j i = 0 := not_not.mp fun h ↦ (mem_complementSegment.mp hi) (mem_rowSupport.mpr h)
  refine ⟨?_, ?_⟩
  · have hs : (H *ᵥ Pi.single i (1 : ZMod 2)) j = 0 := by
      change H j ⬝ᵥ Pi.single i (1 : ZMod 2) = 0; simp [hi0]
    rw [Matrix.mulVec_add, Pi.add_apply, hs, add_zero]
  · let S' := complementSegment (rowSupport H j); let e' := e + Pi.single i (1 : ZMod 2)
    have hiS : i ∈ S' := hi
    by_cases hei : e i = 0
    · have hsub : errorSubpattern S' e' = insert i (errorSubpattern S' e) := by
        ext k; by_cases hki : k = i <;> simp [e', hki, hiS, hei, Pi.single_eq_of_ne]
      have hc : (errorSubpattern S' e').card = (errorSubpattern S' e).card + 1 := by
        rw [hsub, Finset.card_insert_of_notMem (by simp [hei])]
      change Even (errorSubpattern S' e').card ↔ Odd (errorSubpattern S' e).card
      rw [hc, Nat.even_add_one, Nat.not_even_iff_odd]
    · have hei1 : e i = 1 := (zmod_two_eq_zero_or_one (e i)).resolve_left hei
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      have hsub : errorSubpattern S' e' = (errorSubpattern S' e).erase i := by
        ext k; by_cases hki : k = i <;> simp [e', hki, hei1, h11, Pi.single_eq_of_ne]
      have hc : (errorSubpattern S' e').card + 1 = (errorSubpattern S' e).card := by
        rw [hsub, Finset.card_erase_add_one (mem_errorSubpattern.mpr ⟨hiS, hei⟩)]
      change Even (errorSubpattern S' e').card ↔ Odd (errorSubpattern S' e).card
      rw [← hc, ← Nat.not_even_iff_odd, Nat.even_add_one, not_not]

/-! ### Elementary Row Operations and Code Invariance -/

/-- Left-multiplying a parity-check matrix by a unit matrix preserves parity-check status for the
same linear code. -/
theorem isParityCheckMatrix_mul_of_isUnit {F ι σ : Type*} [Field F] [Fintype ι] [Fintype σ]
    [DecidableEq σ] {C : LinearCode F ι} {H : Matrix σ ι F} {P : Matrix σ σ F}
    (hH : C.IsParityCheckMatrix H) (hP : IsUnit P) : C.IsParityCheckMatrix (P * H) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH ⊢
  rw [Matrix.checkedBy_mul_of_isUnit hP H, hH]

/-- Elementary row addition replacing row `j₁` of `H` with `H j₁ + H j₂`. -/
def addRow {F ι σ : Type*} [Add F] [DecidableEq σ] (H : Matrix σ ι F) (j₁ j₂ : σ) :
    Matrix σ ι F := Matrix.of fun i k ↦ if i = j₁ then H j₁ k + H j₂ k else H i k
/-- Definitional unfolding of `addRow`. -/
theorem addRow_def {F ι σ : Type*} [Add F] [DecidableEq σ] (H : Matrix σ ι F) (j₁ j₂ : σ) :
    addRow H j₁ j₂ = Matrix.of fun i k ↦ if i = j₁ then H j₁ k + H j₂ k else H i k := by
  rw [addRow]
/-- Row `j₁` of `addRow H j₁ j₂` is `H j₁ + H j₂`. -/
@[simp]
theorem addRow_apply_self {F ι σ : Type*} [Add F] [DecidableEq σ]
    (H : Matrix σ ι F) (j₁ j₂ : σ) : addRow H j₁ j₂ j₁ = H j₁ + H j₂ := by ext k; simp [addRow]
/-- Every row `j ≠ j₁` is unchanged by `addRow H j₁ j₂`. -/
@[simp]
theorem addRow_apply_of_ne {F ι σ : Type*} [Add F] [DecidableEq σ]
    (H : Matrix σ ι F) {j₁ j₂ j : σ} (hj : j ≠ j₁) : addRow H j₁ j₂ j = H j := by
  ext k; simp [addRow, hj]

private lemma addRow_eq_mul {F ι σ : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    (H : Matrix σ ι F) (j₁ j₂ : σ) : addRow H j₁ j₂ = (1 + Matrix.single j₁ j₂ (1 : F)) * H := by
  ext i k; rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
  have hsingle : (Matrix.single j₁ j₂ (1 : F) * H) i k = if i = j₁ then H j₂ k else 0 := by
    rw [Matrix.mul_apply]; by_cases hi : i = j₁
    · subst hi; simp [Matrix.single_apply]
    · simp [hi, Ne.symm hi]
  by_cases hi : i = j₁ <;> simp [addRow, hi, hsingle]

private lemma isUnit_one_add_single {F σ : Type*} [CommRing F] [Fintype σ] [DecidableEq σ]
    {j₁ j₂ : σ} (hj : j₁ ≠ j₂) : IsUnit ((1 : Matrix σ σ F) + Matrix.single j₁ j₂ 1) := by
  have hsq : Matrix.single j₁ j₂ (1 : F) * Matrix.single j₁ j₂ 1 = 0 := by
    ext i k; rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun c _ ↦ ?_; simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h2.1.trans h1.2.symm) hj
    all_goals simp
  refine ⟨⟨1 + Matrix.single j₁ j₂ 1, 1 - Matrix.single j₁ j₂ 1, ?_, ?_⟩, rfl⟩ <;>
    · calc _ = 1 - Matrix.single j₁ j₂ (1 : F) * Matrix.single j₁ j₂ 1 := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]

/-- Adding row `j₂` to a distinct row `j₁` updates syndrome entry `j₁` to `(H *ᵥ e) j₁ +
(H *ᵥ e) j₂`, leaves all other syndrome entries unchanged, and preserves `checkedBy`. -/
theorem addRow_mulVec_eq {F ι σ : Type*} [Field F] [Fintype ι] [Finite σ] [DecidableEq σ]
    (H : Matrix σ ι F) {j₁ j₂ : σ} (hj : j₁ ≠ j₂) (e : ι → F) :
    (addRow H j₁ j₂ *ᵥ e) j₁ = (H *ᵥ e) j₁ + (H *ᵥ e) j₂ ∧
      (∀ j ≠ j₁, (addRow H j₁ j₂ *ᵥ e) j = (H *ᵥ e) j) ∧
      (addRow H j₁ j₂).checkedBy = H.checkedBy := by
  have _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨?_, ?_, ?_⟩
  · change (addRow H j₁ j₂ j₁) ⬝ᵥ e = (H j₁) ⬝ᵥ e + (H j₂) ⬝ᵥ e
    rw [addRow_apply_self, add_dotProduct]
  · intro j hjj₁; change (addRow H j₁ j₂ j) ⬝ᵥ e = (H j) ⬝ᵥ e; rw [addRow_apply_of_ne H hjj₁]
  · rw [addRow_eq_mul]; exact Matrix.checkedBy_mul_of_isUnit (isUnit_one_add_single hj) H

/-! ### Nested-Row Segmentation and Worked Example -/

/-- When `supp(h₂) ⊆ supp(h₁)` over `ZMod 2`, the support of `h₁ + h₂` equals the set difference
`supp(h₁) \ supp(h₂)`. -/
theorem supportFinset_add_of_subset {n : ℕ} {h₁ h₂ : Fin n → ZMod 2}
    (hsub : supportFinset h₂ ⊆ supportFinset h₁) :
    supportFinset (h₁ + h₂) = supportFinset h₁ \ supportFinset h₂ := by
  ext i; rw [mem_supportFinset, Finset.mem_sdiff, mem_supportFinset, mem_supportFinset,
    Pi.add_apply]
  have hsubi : h₂ i ≠ 0 → h₁ i ≠ 0 :=
    fun h2 ↦ mem_supportFinset.mp (hsub (mem_supportFinset.mpr h2))
  rcases zmod_two_eq_zero_or_one (h₁ i) with h1 | h1 <;>
    rcases zmod_two_eq_zero_or_one (h₂ i) with h2 | h2
  · simp [h1, h2]
  · exact absurd h1 (by simp [hsubi (by simp [h2])])
  · simp [h1, h2]
  · simp [h1, h2, (by decide : (1 : ZMod 2) + 1 = 0)]

/-- First row of the three-row segmentation example on `Fin 8 → ZMod 2`. -/
def exH1 : Fin 8 → ZMod 2 := ![1, 1, 1, 1, 0, 1, 1, 0]
/-- Second row of the three-row segmentation example on `Fin 8 → ZMod 2`. -/
def exH2 : Fin 8 → ZMod 2 := ![0, 1, 0, 1, 0, 0, 1, 0]
/-- Third row of the three-row segmentation example on `Fin 8 → ZMod 2`. -/
def exH3 : Fin 8 → ZMod 2 := ![0, 1, 0, 1, 1, 0, 1, 1]
/-- Definitional unfolding of `exH1`. -/
theorem exH1_def : exH1 = ![1, 1, 1, 1, 0, 1, 1, 0] := by rw [exH1]
/-- Definitional unfolding of `exH2`. -/
theorem exH2_def : exH2 = ![0, 1, 0, 1, 0, 0, 1, 0] := by rw [exH2]
/-- Definitional unfolding of `exH3`. -/
theorem exH3_def : exH3 = ![0, 1, 0, 1, 1, 0, 1, 1] := by rw [exH3]

/-- Worked three-row segmentation on `Fin 8 → ZMod 2`: subtracting `exH2` from `exH1` and `exH3`
produces three pairwise disjoint segments `{0, 2, 5}`, `{1, 3, 6}`, and `{4, 7}` covering
`Fin 8`, the syndrome conditions `(0, 1, 0)` are jointly satisfiable, and every satisfying error
pattern has odd error sub-pattern weight on all three resulting segments. -/
theorem exH1SubsetH2 :
    supportFinset exH2 = ({1, 3, 6} : Finset (Fin 8)) ∧
      complementSegment (supportFinset exH2) = ({0, 2, 4, 5, 7} : Finset (Fin 8)) ∧
      supportFinset (exH1 + exH2) = ({0, 2, 5} : Finset (Fin 8)) ∧
      supportFinset (exH3 + exH2) = ({4, 7} : Finset (Fin 8)) ∧
      Disjoint (supportFinset (exH1 + exH2)) (supportFinset exH2) ∧
      Disjoint (supportFinset (exH1 + exH2)) (supportFinset (exH3 + exH2)) ∧
      Disjoint (supportFinset exH2) (supportFinset (exH3 + exH2)) ∧
      supportFinset (exH1 + exH2) ∪ supportFinset exH2 ∪ supportFinset (exH3 + exH2) =
        Finset.univ ∧
      (∃ e : Fin 8 → ZMod 2, exH1 ⬝ᵥ e = 0 ∧ exH2 ⬝ᵥ e = 1 ∧ exH3 ⬝ᵥ e = 0) ∧
      (∀ e : Fin 8 → ZMod 2, exH1 ⬝ᵥ e = 0 → exH2 ⬝ᵥ e = 1 → exH3 ⬝ᵥ e = 0 →
          Odd (errorSubpattern (supportFinset (exH1 + exH2)) e).card ∧
            Odd (errorSubpattern (supportFinset exH2) e).card ∧
            Odd (errorSubpattern (supportFinset (exH3 + exH2)) e).card) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hs2 : supportFinset exH2 = ({1, 3, 6} : Finset (Fin 8)) := by
    ext i; fin_cases i <;> simp [mem_supportFinset, exH2]
  have hc2 : complementSegment (supportFinset exH2) = ({0, 2, 4, 5, 7} : Finset (Fin 8)) := by
    rw [hs2]; ext i; fin_cases i <;> simp [mem_complementSegment]
  have hs1' : supportFinset (exH1 + exH2) = ({0, 2, 5} : Finset (Fin 8)) := by
    ext i; fin_cases i <;> simp [mem_supportFinset, exH1, exH2, h11]
  have hs3' : supportFinset (exH3 + exH2) = ({4, 7} : Finset (Fin 8)) := by
    ext i; fin_cases i <;> simp [mem_supportFinset, exH3, exH2, h11]
  refine ⟨hs2, hc2, hs1', hs3', by rw [hs1', hs2]; decide, by rw [hs1', hs3']; decide,
    by rw [hs2, hs3']; decide, by rw [hs1', hs2, hs3']; decide,
    ⟨![1, 1, 0, 0, 1, 0, 0, 0], by decide, by decide, by decide⟩, fun e he1 he2 he3 ↦ ?_⟩
  let M : Matrix (Fin 3) (Fin 8) (ZMod 2) := Matrix.of ![exH1 + exH2, exH2, exH3 + exH2]
  have hM0 : M 0 = exH1 + exH2 := rfl; have hM1 : M 1 = exH2 := rfl
  have hM2 : M 2 = exH3 + exH2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simpa [rowSupport_def, hM0] using (syndrome_eq_one_iff_odd M 0 e).mp
      (by change (exH1 + exH2) ⬝ᵥ e = 1; rw [add_dotProduct, he1, he2, zero_add])
  · simpa [rowSupport_def, hM1] using (syndrome_eq_one_iff_odd M 1 e).mp he2
  · simpa [rowSupport_def, hM2] using (syndrome_eq_one_iff_odd M 2 e).mp
      (by change (exH3 + exH2) ⬝ᵥ e = 1; rw [add_dotProduct, he3, he2, zero_add])

/-- Counterexample note for the worked example: no binary vector with `exH2 ⬝ᵥ e = 1` and
`exH3 ⬝ᵥ e = 0` can have an even-weight error sub-pattern on `supp(exH3 + exH2)`. -/
theorem exH1SubsetH2_syndrome_erratum :
    ¬ ∃ e : Fin 8 → ZMod 2, exH2 ⬝ᵥ e = 1 ∧ exH3 ⬝ᵥ e = 0 ∧
        Even (errorSubpattern (supportFinset (exH3 + exH2)) e).card := by
  rintro ⟨e, he2, he3, heven⟩
  let M : Matrix (Fin 1) (Fin 8) (ZMod 2) := Matrix.of ![exH3 + exH2]
  have hM0 : M 0 = exH3 + exH2 := rfl
  have hodd : Odd (errorSubpattern (supportFinset (exH3 + exH2)) e).card := by
    simpa [rowSupport_def, hM0] using (syndrome_eq_one_iff_odd M 0 e).mp
      (by change (exH3 + exH2) ⬝ᵥ e = 1; rw [add_dotProduct, he3, he2, zero_add])
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- Complement segment parity is unconstrained by `exH2 ⬝ᵥ e = 1`: witnesses exist with both
even and odd error sub-pattern weights on `complementSegment (supportFinset exH2)`. -/
theorem exH1SubsetH2_complement_unconstrained :
    ∃ eEven eOdd : Fin 8 → ZMod 2, exH2 ⬝ᵥ eEven = 1 ∧ exH2 ⬝ᵥ eOdd = 1 ∧
      Even (errorSubpattern (complementSegment (supportFinset exH2)) eEven).card ∧
      Odd (errorSubpattern (complementSegment (supportFinset exH2)) eOdd).card := by
  let eEven : Fin 8 → ZMod 2 := ![0, 1, 0, 0, 0, 0, 0, 0]
  let M : Matrix (Fin 1) (Fin 8) (ZMod 2) := Matrix.of ![exH2]
  have hM0 : M 0 = exH2 := rfl
  have h0 : (0 : Fin 8) ∈ complementSegment (rowSupport M 0) := by simp [rowSupport_def, hM0, exH2]
  have hflip := complement_parity_unconstrained M 0 eEven h0
  have hdot : exH2 ⬝ᵥ eEven = 1 := by decide
  have heven : Even (errorSubpattern (complementSegment (supportFinset exH2)) eEven).card := by
    have hem : errorSubpattern (complementSegment (supportFinset exH2)) eEven = ∅ := by
      ext i; fin_cases i <;> simp [mem_errorSubpattern, mem_supportFinset, exH2, eEven]
    simp [hem]
  have hiff : Even (errorSubpattern (complementSegment (supportFinset exH2))
        (eEven + Pi.single 0 1)).card ↔
      Odd (errorSubpattern (complementSegment (supportFinset exH2)) eEven).card := by
    simpa [rowSupport_def, hM0] using hflip.2
  refine ⟨eEven, eEven + Pi.single 0 1, hdot, ?_, heven, ?_⟩
  · change (M *ᵥ (eEven + Pi.single 0 1)) 0 = 1; rw [hflip.1]; exact hdot
  · exact Nat.not_even_iff_odd.mp fun h ↦ Nat.not_even_iff_odd.mpr (hiff.mp h) heven

/-- General two-row nested segmentation: when `h₁ = 1` and `supp(h₂) ⊆ supp(h₁)`, `supp(h₂)` and
`supp(h₁ + h₂)` form a disjoint partition of `Fin n` with additive syndrome update. -/
theorem nestedTwoRow_segmentation {n : ℕ} {h₁ h₂ : Fin n → ZMod 2}
    (hsub : supportFinset h₂ ⊆ supportFinset h₁) (h1 : h₁ = 1) (e : Fin n → ZMod 2) :
    supportFinset (h₁ + h₂) = Finset.univ \ supportFinset h₂ ∧
      Disjoint (supportFinset h₂) (supportFinset (h₁ + h₂)) ∧
      supportFinset h₂ ∪ supportFinset (h₁ + h₂) = Finset.univ ∧
      (supportFinset (h₁ + h₂)).card = n - (supportFinset h₂).card ∧
      (h₁ + h₂) ⬝ᵥ e = h₁ ⬝ᵥ e + h₂ ⬝ᵥ e := by
  have huniv : supportFinset h₁ = Finset.univ := by ext i; simp [h1, mem_supportFinset]
  have hsdiff : supportFinset (h₁ + h₂) = Finset.univ \ supportFinset h₂ := by
    rw [supportFinset_add_of_subset hsub, huniv]
  refine ⟨hsdiff, by rw [hsdiff]; exact disjoint_sdiff_self_right,
    by rw [hsdiff]; exact Finset.union_sdiff_of_subset (Finset.subset_univ _), ?_,
    add_dotProduct h₁ h₂ e⟩
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]

/-- General three-row nested segmentation: when `h₁ = 1` and `supp(h₅) ⊆ supp(h₄) ⊆ supp(h₁)`,
`supp(h₁ + h₄)`, `supp(h₄ + h₅)`, and `supp(h₅)` form a pairwise disjoint partition of `Fin n`
with additive syndrome updates. -/
theorem nestedThreeRow_segmentation {n : ℕ} {h₁ h₄ h₅ : Fin n → ZMod 2}
    (h54 : supportFinset h₅ ⊆ supportFinset h₄)
    (h41 : supportFinset h₄ ⊆ supportFinset h₁) (h1 : h₁ = 1) (e : Fin n → ZMod 2) :
    supportFinset (h₁ + h₄) = Finset.univ \ supportFinset h₄ ∧
      supportFinset (h₄ + h₅) = supportFinset h₄ \ supportFinset h₅ ∧
      Disjoint (supportFinset (h₁ + h₄)) (supportFinset (h₄ + h₅)) ∧
      Disjoint (supportFinset (h₁ + h₄)) (supportFinset h₅) ∧
      Disjoint (supportFinset (h₄ + h₅)) (supportFinset h₅) ∧
      supportFinset (h₁ + h₄) ∪ supportFinset (h₄ + h₅) ∪ supportFinset h₅ = Finset.univ ∧
      (supportFinset (h₁ + h₄)).card = n - (supportFinset h₄).card ∧
      (supportFinset (h₄ + h₅)).card = (supportFinset h₄).card - (supportFinset h₅).card ∧
      (h₁ + h₄) ⬝ᵥ e = h₁ ⬝ᵥ e + h₄ ⬝ᵥ e ∧ (h₄ + h₅) ⬝ᵥ e = h₄ ⬝ᵥ e + h₅ ⬝ᵥ e := by
  have huniv : supportFinset h₁ = Finset.univ := by ext i; simp [h1, mem_supportFinset]
  have hs14 : supportFinset (h₁ + h₄) = Finset.univ \ supportFinset h₄ := by
    rw [supportFinset_add_of_subset h41, huniv]
  have hs45 := supportFinset_add_of_subset h54
  refine ⟨hs14, hs45, ?_, ?_, by rw [hs45]; exact disjoint_sdiff_self_left, ?_, ?_, ?_,
    add_dotProduct h₁ h₄ e, add_dotProduct h₄ h₅ e⟩
  · rw [hs14, hs45]; exact Finset.disjoint_left.mpr fun _ hx hy ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  · rw [hs14]; exact Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hx).2 (h54 hy)
  · rw [hs14, hs45, Finset.union_assoc, Finset.sdiff_union_of_subset h54,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
  · rw [hs14, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  · rw [hs45, Finset.card_sdiff, Finset.inter_eq_left.mpr h54]

/-! ### Bitonic Sorter Stage Count -/

/-- Number of stages `∑_{ψ=1}^m ψ` in a bitonic sorting network of size `2 ^ m`. -/
def bitonicStages (m : ℕ) : ℕ := ∑ ψ ∈ Finset.Icc 1 m, ψ
/-- Definitional unfolding of `bitonicStages`. -/
theorem bitonicStages_def (m : ℕ) : bitonicStages m = ∑ ψ ∈ Finset.Icc 1 m, ψ := by
  rw [bitonicStages]
/-- Zero-stage bitonic sorter has `0` stages. -/
@[simp]
theorem bitonicStages_zero : bitonicStages 0 = 0 := by simp [bitonicStages]

/-- Recurrence for `bitonicStages (m + 1)`. -/
theorem bitonicStages_succ (m : ℕ) : bitonicStages (m + 1) = bitonicStages m + (m + 1) := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext ψ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [bitonicStages_def, bitonicStages_def, hIcc, Finset.sum_insert (by simp), add_comm]

/-- Closed form `bitonicStages m = m * (m + 1) / 2` and `2 * bitonicStages m = m * (m + 1)`. -/
theorem bitonicStages_eq (m : ℕ) :
    bitonicStages m = m * (m + 1) / 2 ∧ 2 * bitonicStages m = m * (m + 1) := by
  have h2 : 2 * bitonicStages m = m * (m + 1) := by
    induction m with | zero => simp | succ k ih => rw [bitonicStages_succ, mul_add, ih]; ring
  exact ⟨by omega, h2⟩

/-- Concrete stage counts `bitonicStages 6 = 21` and `bitonicStages 5 = 15`. -/
theorem bitonicStages_examples : bitonicStages 6 = 21 ∧ bitonicStages 5 = 15 := by
  have h6 := (bitonicStages_eq 6).1; have h5 := (bitonicStages_eq 5).1; omega

/-- `bitonicStages` is monotone in `m`. -/
theorem bitonicStages_mono : Monotone bitonicStages := fun _ _ hab ↦ by
  rw [bitonicStages_def, bitonicStages_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hab)

/-! ### Constrained Search Space Size -/

/-- Sum of binomial coefficients `m.choose ℓ` over `ℓ ≤ m` of parity `b : ZMod 2` equals
`2 ^ (m - 1)` whenever `1 ≤ m`. -/
theorem sum_choose_parity {m : ℕ} (hm : 1 ≤ m) (b : ZMod 2) :
    ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = b), m.choose ℓ =
      2 ^ (m - 1) := by
  let S₀ := ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = 0), m.choose ℓ
  let S₁ := ∑ ℓ ∈ (Finset.range (m + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = 1), m.choose ℓ
  have hnot0 : (fun ℓ : ℕ ↦ ¬ ((ℓ : ZMod 2) = 0)) = fun ℓ : ℕ ↦ (ℓ : ZMod 2) = 1 := by
    ext ℓ; rcases zmod_two_eq_zero_or_one (ℓ : ZMod 2) with h | h <;> simp [h]
  have hsum_add : S₀ + S₁ = 2 ^ m := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
      (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = 0) (fun ℓ ↦ m.choose ℓ)
    simp only [hnot0] at hsplit; rw [hsplit, Nat.sum_range_choose]
  have halt : (S₀ : ℤ) - (S₁ : ℤ) = 0 := by
    have hzero := Int.alternating_sum_range_choose_of_ne (by omega : m ≠ 0)
    have hite : (∑ ℓ ∈ Finset.range (m + 1), ((-1 : ℤ) ^ ℓ * (m.choose ℓ : ℤ))) =
        ∑ ℓ ∈ Finset.range (m + 1),
          if (ℓ : ZMod 2) = 0 then (m.choose ℓ : ℤ) else -(m.choose ℓ : ℤ) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases h0 : (ℓ : ZMod 2) = 0
      · simp [h0, ((zmod_two_eq_zero_iff_even ℓ).mp h0).neg_one_pow]
      · have h1 := (zmod_two_eq_zero_or_one (ℓ : ZMod 2)).resolve_left h0
        simp [h0, ((zmod_two_eq_one_iff_odd ℓ).mp h1).neg_one_pow]
    rw [hite, Finset.sum_ite] at hzero; simp only [hnot0, Finset.sum_neg_distrib] at hzero
    push_cast [S₀, S₁]; linarith
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ (m - 1 + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - 1) := pow_succ' _ _
  rcases zmod_two_eq_zero_or_one b with rfl | rfl
  · change S₀ = 2 ^ (m - 1); omega
  · change S₁ = 2 ^ (m - 1); omega

/-- Binary error patterns `e : Fin n → ZMod 2` satisfying the parity-check syndrome constraints
`(H *ᵥ e) (rows t) = s t` for every `t : Fin p`. -/
def constrainedSearchSpace {m n p : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rows : Fin p → Fin m) (s : Fin p → ZMod 2) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun e ↦ ∀ t : Fin p, (H *ᵥ e) (rows t) = s t
/-- Definitional unfolding of `constrainedSearchSpace`. -/
theorem constrainedSearchSpace_def {m n p : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rows : Fin p → Fin m) (s : Fin p → ZMod 2) :
    constrainedSearchSpace H rows s =
      Finset.univ.filter fun e ↦ ∀ t : Fin p, (H *ᵥ e) (rows t) = s t := by
  rw [constrainedSearchSpace]
/-- Membership in `constrainedSearchSpace H rows s` iff `(H *ᵥ e) (rows t) = s t` for all `t`. -/
@[simp]
theorem mem_constrainedSearchSpace {m n p : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {rows : Fin p → Fin m} {s : Fin p → ZMod 2} {e : Fin n → ZMod 2} :
    e ∈ constrainedSearchSpace H rows s ↔ ∀ t : Fin p, (H *ᵥ e) (rows t) = s t := by
  simp [constrainedSearchSpace]
/-- Membership in `constrainedSearchSpace H rows s` via error sub-pattern cardinalities mod `2`. -/
theorem mem_constrainedSearchSpace_iff_card {m n p : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    {rows : Fin p → Fin m} {s : Fin p → ZMod 2} {e : Fin n → ZMod 2} :
    e ∈ constrainedSearchSpace H rows s ↔
      ∀ t : Fin p, ((errorSubpattern (rowSupport H (rows t)) e).card : ZMod 2) = s t := by
  simp_rw [mem_constrainedSearchSpace, mulVec_eq_card_errorSubpattern]

private lemma card_filter_powerset_zmod {n : ℕ} (A : Finset (Fin n)) (b : ZMod 2) :
    (A.powerset.filter fun E ↦ (E.card : ZMod 2) = b).card =
      ∑ ℓ ∈ (Finset.range (A.card + 1)).filter (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = b),
        A.card.choose ℓ := by
  rw [Finset.card_filter,
    Finset.sum_powerset_apply_card (fun k ↦ if (k : ZMod 2) = b then 1 else 0)]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

private def indicatorVec {n : ℕ} (U : Finset (Fin n)) (i : Fin n) : ZMod 2 :=
  if i ∈ U then 1 else 0

private lemma supportFinset_indicatorVec {n : ℕ} (U : Finset (Fin n)) :
    supportFinset (indicatorVec U) = U := by ext i; simp [mem_supportFinset, indicatorVec]

private lemma indicatorVec_supportFinset {n : ℕ} (e : Fin n → ZMod 2) :
    indicatorVec (supportFinset e) = e := by
  ext i; rw [indicatorVec]; by_cases hi : e i = 0
  · simp [mem_supportFinset, hi]
  · simp [mem_supportFinset, (zmod_two_eq_zero_or_one (e i)).resolve_left hi]

private lemma seg_union_inter {n p : ℕ} {S : Fin p → Finset (Fin n)} {R : Finset (Fin n)}
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (S t₁) (S t₂)) (hRdisj : ∀ t, Disjoint (S t) R)
    {E : Fin p → Finset (Fin n)} {E₀ : Finset (Fin n)}
    (hE : ∀ t, E t ⊆ S t) (hE₀ : E₀ ⊆ R) (t : Fin p) :
    S t ∩ ((Finset.univ.biUnion E) ∪ E₀) = E t := by
  ext i; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  refine ⟨?_, fun hi ↦ ⟨hE t hi, Or.inl ⟨t, hi⟩⟩⟩
  rintro ⟨hiS, ⟨t', hit'⟩ | hiE₀⟩
  · by_cases ht : t' = t
    · subst ht; exact hit'
    · exact absurd (hE t' hit') (Finset.disjoint_left.mp (hdisj (Ne.symm ht)) hiS)
  · exact absurd (hE₀ hiE₀) (Finset.disjoint_left.mp (hRdisj t) hiS)

/-- Product-of-sums decomposition for `constrainedSearchSpace` on pairwise disjoint segment
supports. -/
theorem constrainedSearchSpace_card_eq_prod {m n p : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rows : Fin p → Fin m) (s : Fin p → ZMod 2)
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (rowSupport H (rows t₁)) (rowSupport H (rows t₂))) :
    (constrainedSearchSpace H rows s).card =
      (∏ t : Fin p,
        ∑ ℓ ∈ (Finset.range ((rowSupport H (rows t)).card + 1)).filter
          (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = s t),
          (rowSupport H (rows t)).card.choose ℓ) *
        2 ^ (n - ∑ t : Fin p, (rowSupport H (rows t)).card) := by
  let S : Fin p → Finset (Fin n) := fun t ↦ rowSupport H (rows t)
  let R : Finset (Fin n) := Finset.univ \ Finset.univ.biUnion S
  let segPart (t : Fin p) := (S t).powerset.filter fun E ↦ (E.card : ZMod 2) = s t
  have hRdisj : ∀ t, Disjoint (S t) R := fun t ↦ Finset.disjoint_left.mpr fun x hx hR ↦
    (Finset.mem_sdiff.mp hR).2 (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hx⟩)
  have heq : {e : Fin n → ZMod 2 // e ∈ constrainedSearchSpace H rows s} ≃
      (∀ t : Fin p, {E : Finset (Fin n) // E ∈ segPart t}) ×
        {E₀ : Finset (Fin n) // E₀ ∈ R.powerset} :=
    { toFun := fun e ↦ (fun t ↦ ⟨errorSubpattern (S t) e.1, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_left,
            (mem_constrainedSearchSpace_iff_card.mp e.2) t⟩⟩,
        ⟨errorSubpattern R e.1, Finset.mem_powerset.mpr Finset.inter_subset_left⟩)
      invFun := fun ⟨f, E₀⟩ ↦ ⟨indicatorVec ((Finset.univ.biUnion fun t ↦ (f t).1) ∪ E₀.1), by
        rw [mem_constrainedSearchSpace_iff_card]; intro t
        rw [errorSubpattern_def, supportFinset_indicatorVec, seg_union_inter hdisj hRdisj
          (fun u ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp (f u).2).1)
          (Finset.mem_powerset.mp E₀.2) t]
        exact (Finset.mem_filter.mp (f t).2).2⟩
      left_inv := fun e ↦ Subtype.ext <| by
        have hU : (Finset.univ.biUnion fun t ↦ errorSubpattern (S t) e.1) ∪
            errorSubpattern R e.1 = supportFinset e.1 := by
          ext i; simp only [errorSubpattern_def, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_inter, R, Finset.mem_sdiff]
          by_cases hmem : ∃ t, i ∈ S t
          · rcases hmem with ⟨t, ht⟩
            exact ⟨by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h, fun h ↦ Or.inl ⟨t, ht, h⟩⟩
          · exact ⟨by rintro (⟨_, _, h⟩ | ⟨_, h⟩) <;> exact h, fun h ↦ Or.inr ⟨hmem, h⟩⟩
        dsimp only; rw [hU, indicatorVec_supportFinset]
      right_inv := fun ⟨f, E₀⟩ ↦ by
        have hfsub : ∀ t, (f t).1 ⊆ S t := fun t ↦
          Finset.mem_powerset.mp (Finset.mem_filter.mp (f t).2).1
        have hE₀sub : E₀.1 ⊆ R := Finset.mem_powerset.mp E₀.2
        refine Prod.ext (funext fun t ↦ Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only; rw [errorSubpattern_def, supportFinset_indicatorVec,
            seg_union_inter hdisj hRdisj hfsub hE₀sub t]
        · dsimp only; rw [errorSubpattern_def, supportFinset_indicatorVec]; ext i
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
            true_and]
          refine ⟨?_, fun hi ↦ ⟨hE₀sub hi, Or.inr hi⟩⟩
          rintro ⟨hiR, ⟨t, hit⟩ | hiE₀⟩
          · exact absurd (hfsub t hit) (Finset.disjoint_left.mp (hRdisj t).symm hiR)
          · exact hiE₀ }
  have hcard := Fintype.card_congr heq
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_pi, Finset.card_powerset] at hcard
  have hbiU := Finset.card_biUnion (s := Finset.univ) (t := S) fun t₁ _ t₂ _ ht ↦ hdisj ht
  have hRcard : R.card = n - ∑ t : Fin p, (S t).card := by
    rw [← hbiU]; simp only [R, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  rw [hcard, hRcard]; congr 1
  exact Finset.prod_congr rfl fun t _ ↦ card_filter_powerset_zmod (S t) (s t)

/-- Search-space size under a single parity-check row constraint `j` equals `2 ^ (n - 1)` whenever
`rowSupport H j` is nonempty, matching the single-constraint combinatorial product formula. -/
theorem constrainedSearchSpace_card_single {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (j : Fin m) (b : ZMod 2) (hne : (rowSupport H j).Nonempty) :
    (constrainedSearchSpace H (fun _ : Fin 1 ↦ j) (fun _ : Fin 1 ↦ b)).card =
      (∑ ℓ ∈ (Finset.range ((rowSupport H j).card + 1)).filter
        (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = b),
        (rowSupport H j).card.choose ℓ) * 2 ^ (n - (rowSupport H j).card) ∧
      (constrainedSearchSpace H (fun _ : Fin 1 ↦ j) (fun _ : Fin 1 ↦ b)).card = 2 ^ (n - 1) := by
  have hdisj : Pairwise fun t₁ t₂ : Fin 1 ↦
      Disjoint (rowSupport H ((fun _ ↦ j) t₁)) (rowSupport H ((fun _ ↦ j) t₂)) :=
    fun t₁ t₂ ht ↦ absurd (Subsingleton.elim t₁ t₂) ht
  have hprod := constrainedSearchSpace_card_eq_prod
    H (fun _ : Fin 1 ↦ j) (fun _ : Fin 1 ↦ b) hdisj
  simp only [Fin.prod_univ_one, Fin.sum_univ_one] at hprod
  refine ⟨hprod, ?_⟩
  have hlen : (rowSupport H j).card ≤ n := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (rowSupport H j)
  have hpos := Finset.Nonempty.card_pos hne
  rw [hprod, sum_choose_parity hpos b, ← pow_add]; congr 1; omega

/-- Search-space size under `p` pairwise-disjoint nonempty parity-check rows: `p ≤ n` and the
constrained search space has cardinality `2 ^ (n - p)`. -/
theorem constrainedSearchSpace_card {m n p : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (rows : Fin p → Fin m) (s : Fin p → ZMod 2)
    (hdisj : Pairwise fun t₁ t₂ ↦ Disjoint (rowSupport H (rows t₁)) (rowSupport H (rows t₂)))
    (hne : ∀ t : Fin p, (rowSupport H (rows t)).Nonempty) :
    p ≤ n ∧ (constrainedSearchSpace H rows s).card = 2 ^ (n - p) := by
  let S : Fin p → Finset (Fin n) := fun t ↦ rowSupport H (rows t)
  have hle_sum : p ≤ ∑ t : Fin p, (S t).card := by
    calc p = ∑ _t : Fin p, 1 := by simp
      _ ≤ ∑ t : Fin p, (S t).card := Finset.sum_le_sum fun t _ ↦ Finset.Nonempty.card_pos (hne t)
  have hbiU_le : ∑ t : Fin p, (S t).card ≤ n := by
    rw [← Finset.card_biUnion fun t₁ _ t₂ _ ht ↦ hdisj ht]
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion S)
  refine ⟨hle_sum.trans hbiU_le, ?_⟩
  have hprod : ∏ t : Fin p, ∑ ℓ ∈ (Finset.range ((S t).card + 1)).filter
      (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = s t), (S t).card.choose ℓ =
      2 ^ ∑ t : Fin p, ((S t).card - 1) :=
    (Finset.prod_congr rfl fun t _ ↦ sum_choose_parity (Finset.Nonempty.card_pos (hne t)) (s t)
      ).trans (Finset.prod_pow_eq_pow_sum _ _ _)
  have hadd_sum : (∑ t : Fin p, ((S t).card - 1)) + p = ∑ t : Fin p, (S t).card := by
    calc (∑ t : Fin p, ((S t).card - 1)) + p
        = (∑ t : Fin p, ((S t).card - 1)) + ∑ _t : Fin p, 1 := by simp
      _ = ∑ t : Fin p, ((S t).card - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ t : Fin p, (S t).card := Finset.sum_congr rfl fun t _ ↦ by
          have ht : 0 < (S t).card := Finset.Nonempty.card_pos (hne t); omega
  have hsub_sum : ∑ t : Fin p, ((S t).card - 1) = (∑ t : Fin p, (S t).card) - p :=
    Nat.eq_sub_of_add_eq hadd_sum
  rw [constrainedSearchSpace_card_eq_prod H rows s hdisj]
  change (∏ t : Fin p, ∑ ℓ ∈ (Finset.range ((S t).card + 1)).filter
    (fun ℓ : ℕ ↦ (ℓ : ZMod 2) = s t), (S t).card.choose ℓ) *
    2 ^ (n - ∑ t : Fin p, (S t).card) = 2 ^ (n - p)
  rw [hprod, hsub_sum, ← pow_add]; congr 1; omega

/-- Every row of a full-rank (row-linearly-independent) binary matrix has nonempty support. -/
theorem rowSupport_nonempty_of_linearIndependent {m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) H.row) (j : Fin m) : (rowSupport H j).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply hli.ne_zero j; ext i; have hni : i ∉ rowSupport H j := by simp [hemp]
  simpa [mem_rowSupport] using hni

/-- Parity-check matrix equivalence, full row rank, pairwise-disjoint row supports, and
constrained search-space size `32` for the worked three-row example `exH1SubsetH2`. -/
theorem exH1SubsetH2_linearCode :
    let H₀ : Matrix (Fin 3) (Fin 8) (ZMod 2) := Matrix.of ![exH1, exH2, exH3]
    let C : LinearCode (ZMod 2) (Fin 8) := H₀.checkedBy
    let H₁ : Matrix (Fin 3) (Fin 8) (ZMod 2) := addRow (addRow H₀ 0 1) 2 1
    C.IsParityCheckMatrix H₀ ∧ C.IsParityCheckMatrix H₁ ∧
      LinearIndependent (ZMod 2) H₁.row ∧
      (Pairwise fun t₁ t₂ : Fin 3 ↦ Disjoint (rowSupport H₁ t₁) (rowSupport H₁ t₂)) ∧
      (constrainedSearchSpace H₁ id ![1, 1, 1]).card = 32 := by
  intro H₀ C H₁
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hH₁0 : H₁ 0 = exH1 + exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 0 = exH1 + exH2
    rw [addRow_apply_of_ne (addRow H₀ 0 1) h02, addRow_apply_self H₀ 0 1]; rfl
  have hH₁1 : H₁ 1 = exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 1 = exH2
    rw [addRow_apply_of_ne (addRow H₀ 0 1) h12, addRow_apply_of_ne H₀ h10]; rfl
  have hH₁2 : H₁ 2 = exH3 + exH2 := by
    change addRow (addRow H₀ 0 1) 2 1 2 = exH3 + exH2
    rw [addRow_apply_self (addRow H₀ 0 1) 2 1, addRow_apply_of_ne H₀ h20,
      addRow_apply_of_ne H₀ h10]
    rfl
  have hPCM0 : C.IsParityCheckMatrix H₀ := Matrix.isParityCheckMatrix_checkedBy H₀
  have hPCM1 : C.IsParityCheckMatrix H₁ := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def]
    exact (addRow_mulVec_eq (addRow H₀ 0 1) h21 0).2.2.trans (addRow_mulVec_eq H₀ h01 0).2.2
  have hli : LinearIndependent (ZMod 2) H₁.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hg' : g 0 • H₁ 0 + g 1 • H₁ 1 + g 2 • H₁ 2 = 0 := by
      simpa [Fin.sum_univ_three, Matrix.row] using hg
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hg0 : g 0 = 0 := by
      simpa [hH₁0, hH₁1, hH₁2, exH1, exH2, exH3] using congrFun hg' 0
    have hg1 : g 1 = 0 := by
      simpa [hH₁0, hH₁1, hH₁2, exH1, exH2, exH3, h11] using congrFun hg' 1
    have hg2 : g 2 = 0 := by
      simpa [hH₁0, hH₁1, hH₁2, exH1, exH2, exH3, h11] using congrFun hg' 4
    fin_cases t <;> assumption
  have hex := exH1SubsetH2
  have hd01 : Disjoint (supportFinset (exH1 + exH2)) (supportFinset exH2) := hex.2.2.2.2.1
  have hd02 : Disjoint (supportFinset (exH1 + exH2)) (supportFinset (exH3 + exH2)) :=
    hex.2.2.2.2.2.1
  have hd12 : Disjoint (supportFinset exH2) (supportFinset (exH3 + exH2)) :=
    hex.2.2.2.2.2.2.1
  have hdisj : Pairwise fun t₁ t₂ : Fin 3 ↦ Disjoint (rowSupport H₁ t₁) (rowSupport H₁ t₂) := by
    intro t₁ t₂ ht
    rw [rowSupport_def, rowSupport_def]
    fin_cases t₁ <;> fin_cases t₂
    · exact absurd rfl ht
    · simpa [hH₁0, hH₁1] using hd01
    · simpa [hH₁0, hH₁2] using hd02
    · simpa [hH₁1, hH₁0] using hd01.symm
    · exact absurd rfl ht
    · simpa [hH₁1, hH₁2] using hd12
    · simpa [hH₁2, hH₁0] using hd02.symm
    · simpa [hH₁2, hH₁1] using hd12.symm
    · exact absurd rfl ht
  have hne : ∀ t : Fin 3, (rowSupport H₁ (id t)).Nonempty :=
    fun t ↦ rowSupport_nonempty_of_linearIndependent hli t
  have hcard : (constrainedSearchSpace H₁ id ![1, 1, 1]).card = 32 := by
    simpa using (constrainedSearchSpace_card H₁ id ![1, 1, 1] hdisj hne).2
  exact ⟨hPCM0, hPCM1, hli, hdisj, hcard⟩

/-- Literal impossibility for the eBCH(128, 106) typo (`main.tex:615,1105`): `h₂ = 1` forces
`supp(h₂) = Finset.univ`, which cannot be a proper subset of `supp(h₁)`. -/
theorem ebch128_literal_h2_eq_one_impossible :
    ¬ ∃ h₁ h₂ : Fin 128 → ZMod 2,
      supportFinset h₂ ⊂ supportFinset h₁ ∧ h₂ = 1 ∧ (supportFinset h₂).card = 64 := by
  rintro ⟨h₁, h₂, hssub, hh2, _⟩
  have huniv : supportFinset h₂ = Finset.univ := by ext i; simp [hh2, mem_supportFinset]
  exact hssub.2 (by rw [huniv]; exact Finset.subset_univ _)

private lemma supportFinset_prefix {k n : ℕ} (hk : k ≤ n) :
    supportFinset (fun i : Fin n ↦ if (i : ℕ) < k then (1 : ZMod 2) else 0) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) := by
  ext i
  simp only [mem_supportFinset, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
  · rintro ⟨j, rfl⟩; exact j.2

private lemma card_supportFinset_prefix {k n : ℕ} (hk : k ≤ n) :
    (supportFinset (fun i : Fin n ↦ if (i : ℕ) < k then (1 : ZMod 2) else 0)).card = k := by
  rw [supportFinset_prefix hk, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
    Finset.card_univ, Fintype.card_fin]

/-- Explicit non-vacuity witnesses for the corrected eBCH(128, 106) two-row segmentation
(`main.tex:615,1105`) and the PAC(64, 44) three-row segmentation (`main.tex:616,1105`). -/
theorem ebch128_and_pac64_joint_witness :
    (∃ h₁ h₂ : Fin 128 → ZMod 2, h₁ = 1 ∧ supportFinset h₂ ⊂ supportFinset h₁ ∧
      (supportFinset h₁).card = 128 ∧ (supportFinset h₂).card = 64 ∧
      supportFinset (h₁ + h₂) = Finset.univ \ supportFinset h₂ ∧
      Disjoint (supportFinset h₂) (supportFinset (h₁ + h₂)) ∧
      supportFinset h₂ ∪ supportFinset (h₁ + h₂) = Finset.univ ∧
      (supportFinset (h₁ + h₂)).card = 64 ∧
      (∀ e : Fin 128 → ZMod 2, (h₁ + h₂) ⬝ᵥ e = h₁ ⬝ᵥ e + h₂ ⬝ᵥ e)) ∧
    (∃ k₁ k₄ k₅ : Fin 64 → ZMod 2, k₁ = 1 ∧
      supportFinset k₅ ⊂ supportFinset k₄ ∧ supportFinset k₄ ⊂ supportFinset k₁ ∧
      (supportFinset k₁).card = 64 ∧ (supportFinset k₄).card = 32 ∧
      (supportFinset k₅).card = 16 ∧
      supportFinset (k₁ + k₄) = Finset.univ \ supportFinset k₄ ∧
      supportFinset (k₄ + k₅) = supportFinset k₄ \ supportFinset k₅ ∧
      Disjoint (supportFinset (k₁ + k₄)) (supportFinset (k₄ + k₅)) ∧
      Disjoint (supportFinset (k₁ + k₄)) (supportFinset k₅) ∧
      Disjoint (supportFinset (k₄ + k₅)) (supportFinset k₅) ∧
      supportFinset (k₁ + k₄) ∪ supportFinset (k₄ + k₅) ∪ supportFinset k₅ = Finset.univ ∧
      (supportFinset (k₁ + k₄)).card = 32 ∧ (supportFinset (k₄ + k₅)).card = 16 ∧
      (∀ e : Fin 64 → ZMod 2, (k₁ + k₄) ⬝ᵥ e = k₁ ⬝ᵥ e + k₄ ⬝ᵥ e ∧
        (k₄ + k₅) ⬝ᵥ e = k₄ ⬝ᵥ e + k₅ ⬝ᵥ e)) := by
  refine ⟨?_, ?_⟩
  · let h₁ : Fin 128 → ZMod 2 := 1
    let h₂ : Fin 128 → ZMod 2 := fun i ↦ if (i : ℕ) < 64 then 1 else 0
    have hs1 : supportFinset h₁ = Finset.univ := by ext i; simp [h₁, mem_supportFinset]
    have hsub : supportFinset h₂ ⊆ supportFinset h₁ := by rw [hs1]; exact Finset.subset_univ _
    have hssub : supportFinset h₂ ⊂ supportFinset h₁ := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨⟨64, by decide⟩, ?_, ?_⟩
      · simp [hs1]
      · simp [h₂, mem_supportFinset]
    have hc1 : (supportFinset h₁).card = 128 := by rw [hs1, Finset.card_univ, Fintype.card_fin]
    have hc2 : (supportFinset h₂).card = 64 := card_supportFinset_prefix (by decide : 64 ≤ 128)
    have hseg := nestedTwoRow_segmentation hsub rfl (0 : Fin 128 → ZMod 2)
    refine ⟨h₁, h₂, rfl, hssub, hc1, hc2, hseg.1, hseg.2.1, hseg.2.2.1, ?_, ?_⟩
    · rw [hseg.2.2.2.1, hc2]
    · intro e; exact (nestedTwoRow_segmentation hsub rfl e).2.2.2.2
  · let k₁ : Fin 64 → ZMod 2 := 1
    let k₄ : Fin 64 → ZMod 2 := fun i ↦ if (i : ℕ) < 32 then 1 else 0
    let k₅ : Fin 64 → ZMod 2 := fun i ↦ if (i : ℕ) < 16 then 1 else 0
    have hs1 : supportFinset k₁ = Finset.univ := by ext i; simp [k₁, mem_supportFinset]
    have h41 : supportFinset k₄ ⊆ supportFinset k₁ := by rw [hs1]; exact Finset.subset_univ _
    have h54 : supportFinset k₅ ⊆ supportFinset k₄ := by
      intro i hi
      simp only [k₄, k₅, mem_supportFinset, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
        not_not] at hi ⊢
      omega
    have hss54 : supportFinset k₅ ⊂ supportFinset k₄ := by
      rw [Finset.ssubset_iff_of_subset h54]
      refine ⟨⟨16, by decide⟩, ?_, ?_⟩ <;> simp [k₄, k₅, mem_supportFinset]
    have hss41 : supportFinset k₄ ⊂ supportFinset k₁ := by
      rw [Finset.ssubset_iff_of_subset h41]
      refine ⟨⟨32, by decide⟩, ?_, ?_⟩
      · simp [hs1]
      · simp [k₄, mem_supportFinset]
    have hc1 : (supportFinset k₁).card = 64 := by rw [hs1, Finset.card_univ, Fintype.card_fin]
    have hc4 : (supportFinset k₄).card = 32 := card_supportFinset_prefix (by decide : 32 ≤ 64)
    have hc5 : (supportFinset k₅).card = 16 := card_supportFinset_prefix (by decide : 16 ≤ 64)
    have hseg := nestedThreeRow_segmentation h54 h41 rfl (0 : Fin 64 → ZMod 2)
    refine ⟨k₁, k₄, k₅, rfl, hss54, hss41, hc1, hc4, hc5, hseg.1, hseg.2.1, hseg.2.2.1,
      hseg.2.2.2.1, hseg.2.2.2.2.1, hseg.2.2.2.2.2.1, ?_, ?_, ?_⟩
    · rw [hseg.2.2.2.2.2.2.1, hc4]
    · rw [hseg.2.2.2.2.2.2.2.1, hc4, hc5]
    · intro e
      have hse := nestedThreeRow_segmentation h54 h41 rfl e
      exact ⟨hse.2.2.2.2.2.2.2.2.1, hse.2.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2305_14892

end
