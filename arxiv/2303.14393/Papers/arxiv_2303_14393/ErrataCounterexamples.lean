module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Lucas Callo, George Chen, Yasiru
   Jayasooriya, Leo Li, Jingni Liao, William Liu, Michael Sun, Haibing Wang, "Eigenvalue-less
   matrices from SL$_3(\mathbb{F}_7)$ to PSL$_3(\mathbb{F}_7)$", arXiv:2303.14393 (v1),
   https://arxiv.org/abs/2303.14393. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2303_14393.ConjugacyPrelims
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.GroupSizes
public import Papers.arxiv_2303_14393.MaximalSubgroup
public import Papers.arxiv_2303_14393.RelationsAndPSL

import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_14393.CharPolyAndScaling
import Papers.arxiv_2303_14393.ConjugacyClassification
import Papers.arxiv_2303_14393.SubgroupStructure

/-!
# Counterexamples and Repairs for Verified Source Discrepancies

This module formalizes genuine-carrier counterexamples on `SL(3, ZMod 7)` under standard Lean
axioms for every verified erratum in arXiv:2303.14393v1:

1. The conjugacy-class overview listing `[1, 6]` instead of `[1, 5]`.
2. (a) The commuting dichotomy omitting only `2I, 4I` rather than the full center `{I, 2I, 4I}`.
   (b) The simultaneous conjugacy theorem assuming only equal element orders.
3. The Section 5 subgroup-size list omitting the factor `9` in the third row and stating that the
   Sylow `19` normalizer inside `H` has size `19` or `57`.
4. The Section 1.3 representative stated for `[-1, 4]` having determinant `2` and trace `1`,
   paired with a verified representative `mat64 ∈ [-1, 4]` of order `57`.
5. The Section 4.1 claim that `M ↦ M ^ 11` maps `[i, j]` to itself and inverts `M ↦ M ^ 7`
   on all valid pairs `(i, j)` (which fails on order-`57` classes such as `[0, 4]`, where the
   inverse is `M ↦ M ^ 49`).
6. The entry misprints in Table 1 (`k = 10`) and Table 2 (`k = 8`), whose literally printed
   matrices do not lie in `SL(3, ZMod 7)` and have wrong traces.
7. The Section 7.13 `(b = 1, d = 4)` cubic polynomial misprint `a^3 + 2a^2 + 6` for
   `a^3 + 2a^2 + 6a`.
8. The Section 5 prose remarks (`main.tex:765–779`) claiming conjugates of
   `blockUpperTriangular` intersect nontrivially at most `3` at a time, that elements of multiple
   conjugates are diagonalizable, and that order-`57` subgroups avoid conjugates of
   `blockUpperTriangular`.

## Main declarations

- `mat16Example`, `coe_mat16Example`, `mat16Example_mem_classSet`,
  `mat16Example_hasEigenvalue_three`, `not_hasNoEigenvalue_mat16Example`,
  `orderOf_mat16Example_ne_57`, `pair_1_6_not_mem_validPairs`, `pair_1_5_mem_validPairs`.
- `commuting_pair_one_matM2`, `not_commuting_dichotomy_excluding_only_two_four`,
  `simultaneous_conjugacy_same_order_witness`, `not_simultaneous_conjugacy_of_same_order`.
- `literalThirdList`, `literalThirdList_def`, `literalUnionList`, `literalUnionList_def`,
  `not_mem_literalUnionList_top`, `not_mem_literalUnionList_normalizer`.
- `erratumMatMinus14`, `erratumMatMinus14_def`, `erratumMatMinus14_det_and_trace`,
  `mat64`, `coe_mat64`, `mat64_mem_classSet`, `orderOf_mat64`.
- `matM1_pow_11_counterexample`, `not_pow_11_mapsTo_classSet_0_4`.
- `erratumTable1Pow10`, `erratumTable1Pow10_def`, `erratumTable1Pow10_det_and_trace`,
  `matM2_pow_10_contrast`, `erratumTable2Pow8`, `erratumTable2Pow8_def`,
  `erratumTable2Pow8_det_and_trace`, `mat13Table_pow_8_contrast`.
- `erratumRow14Poly`, `trueRow14Poly`, `erratumRow14Poly_disproof`.
- `diag334`, `diag334_mem_nine_conjugates`, `unipotentTransvection`,
  `unipotentTransvection_not_diagonalizable_and_mem_eight_conjugates`,
  `one_mem_all_57_conjugates_blockUpperTriangular`,
  `exists_mem_conj_blockUpperTriangular_of_natCard_eq_57`,
  `zpowers_matM1_nontrivial_inter_all_conjugates`.
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

/-! ### Erratum 1: `[1, 6]` vs `[1, 5]` in `ConjClassOverview` -/

/-- Companion matrix in `SL(3, ZMod 7)` for the characteristic polynomial `[1, 6]`. -/
def mat16Example : SL(3, ZMod 7) :=
  ⟨mat3 0 0 1 1 0 (-6) 0 1 1, by rw [det_mat3]; decide⟩

/-- Entrywise formula for `mat16Example`. -/
lemma coe_mat16Example :
    (mat16Example : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 0 1 1 0 (-6) 0 1 1 := by
  rfl

/-- `mat16Example` belongs to `classSet 1 6`. -/
theorem mat16Example_mem_classSet : mat16Example ∈ classSet 1 6 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat16Example, trace_mat3, secondCharCoeff_mat3]
  decide

/-- `mat16Example` has eigenvalue `3` in `ZMod 7`. -/
theorem mat16Example_hasEigenvalue_three :
    Module.End.HasEigenvalue (Matrix.toLin' mat16Example.1) 3 := by
  rw [hasEigenvalue_iff_charpoly_eval_eq_zero, charpoly_eq_charPolyPair, coe_mat16Example,
    trace_mat3, secondCharCoeff_mat3, eval_charPolyPair]
  decide

/-- Consequently, `mat16Example` is not eigenvalue-less over `ZMod 7`. -/
theorem not_hasNoEigenvalue_mat16Example : ¬ HasNoEigenvalue mat16Example := by
  rw [hasNoEigenvalue_def]
  push Not
  exact ⟨3, mat16Example_hasEigenvalue_three⟩

/-- `mat16Example` does not have order `57`. -/
theorem orderOf_mat16Example_ne_57 : orderOf mat16Example ≠ 57 := fun h ↦
  not_hasNoEigenvalue_mat16Example (hasNoEigenvalue_of_orderOf_eq_57 h)

/-- `(1, 6)` is not an irreducible valid pair in `SL(3, ZMod 7)`. -/
theorem pair_1_6_not_mem_validPairs : (1, 6) ∉ validPairs := by
  rw [validPairs_def]
  decide

/-- `(1, 5)` is an irreducible valid pair in `SL(3, ZMod 7)`. -/
theorem pair_1_5_mem_validPairs : (1, 5) ∈ validPairs := by
  rw [validPairs_def]
  decide

/-! ### Erratum 2a: Commuting dichotomy excluding only `2I` and `4I` -/

/-- The commuting pair `{1, matM2}` avoids `scalarTwo` and `scalarFour` yet mixes matrices with
and without eigenvalues. -/
theorem commuting_pair_one_matM2 :
    let S : Set SL(3, ZMod 7) := {1, matM2}
    scalarTwo ∉ S ∧
      scalarFour ∉ S ∧
      (∀ A ∈ S, ∀ B ∈ S, Commute A B) ∧
      HasNoEigenvalue matM2 ∧
      ¬ HasNoEigenvalue (1 : SL(3, ZMod 7)) ∧
      ¬ (∀ A ∈ S, ¬ HasNoEigenvalue A) ∧
      ¬ (∀ A ∈ S, HasNoEigenvalue A) := by
  intro S
  have h2_ne_m2 : scalarTwo ≠ matM2 := by
    intro h
    have ho := congrArg orderOf h
    rw [orderOf_scalarTwo, orderOf_matM2] at ho
    exact absurd ho (by decide)
  have h4_ne_m2 : scalarFour ≠ matM2 := by
    intro h
    have ho := congrArg orderOf h
    rw [orderOf_scalarFour, orderOf_matM2] at ho
    exact absurd ho (by decide)
  have h2_not : scalarTwo ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨scalarTwo_ne_one, h2_ne_m2⟩
  have h4_not : scalarFour ∉ S := by
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨scalarFour_ne_one, h4_ne_m2⟩
  have hcomm : ∀ A ∈ S, ∀ B ∈ S, Commute A B := by
    intro A hA B hB
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact Commute.one_left 1
    · exact Commute.one_left matM2
    · exact Commute.one_right matM2
    · exact Commute.refl matM2
  have h1_not : ¬ HasNoEigenvalue (1 : SL(3, ZMod 7)) := by
    intro h
    rcases orderOf_eq_19_or_57_of_noEigen h with ho | ho <;> rw [orderOf_one] at ho <;> omega
  refine ⟨h2_not, h4_not, hcomm, matM2_hasNoEigenvalue, h1_not, ?_, ?_⟩
  · intro hall
    exact hall matM2 (by simp [S]) matM2_hasNoEigenvalue
  · intro hall
    exact h1_not (hall 1 (by simp [S]))

/-- Refutation of the commuting dichotomy when only `2I` and `4I` are excluded instead of the
full center `{I, 2I, 4I}`. -/
theorem not_commuting_dichotomy_excluding_only_two_four :
    ¬ ∀ S : Set SL(3, ZMod 7),
      (∀ A ∈ S, ∀ B ∈ S, Commute A B) →
      scalarTwo ∉ S → scalarFour ∉ S →
      (∀ A ∈ S, ¬ HasNoEigenvalue A) ∨
        (∃ M : SL(3, ZMod 7), HasNoEigenvalue M ∧
          ∀ A ∈ S, HasNoEigenvalue A ∧ ∃ k : ℕ, A = M ^ k) := by
  intro h
  obtain ⟨h2, h4, hcomm, -, -, hnot1, hnot2⟩ := commuting_pair_one_matM2
  rcases h ({1, matM2} : Set SL(3, ZMod 7)) hcomm h2 h4 with hleft | ⟨M, -, hright⟩
  · exact hnot1 hleft
  · exact hnot2 (fun A hA ↦ (hright A hA).1)

/-! ### Erratum 2b: Simultaneous conjugacy assuming only equal element orders -/

/-- Witness tuples `![matM2]` and `![matM2 ^ 2]` satisfy all equal-order power hypotheses yet
are not simultaneously conjugate in `SL(3, ZMod 7)`. -/
theorem simultaneous_conjugacy_same_order_witness :
    let A : Fin 1 → SL(3, ZMod 7) := ![matM2]
    let B : Fin 1 → SL(3, ZMod 7) := ![matM2 ^ 2]
    (∀ i j, Commute (A i) (A j)) ∧
      (∀ i, HasNoEigenvalue (A i)) ∧
      (∀ i j, Commute (B i) (B j)) ∧
      (∀ i, HasNoEigenvalue (B i)) ∧
      HasNoEigenvalue matM2 ∧
      HasNoEigenvalue (matM2 ^ 2) ∧
      orderOf matM2 = 19 ∧
      orderOf (matM2 ^ 2) = 19 ∧
      orderOf matM2 = orderOf (matM2 ^ 2) ∧
      A 0 = matM2 ^ 1 ∧
      B 0 = (matM2 ^ 2) ^ 1 ∧
      Matrix.trace matM2.1 = 0 ∧
      Matrix.trace (matM2 ^ 2).1 = 3 ∧
      ¬ ∃ g : SL(3, ZMod 7), ∀ i, g * A i * g⁻¹ = B i := by
  intro A B
  have hno2 : HasNoEigenvalue (matM2 ^ 2) :=
    hasNoEigenvalue_of_mem_classSet (by rw [validPairs_def]; decide) matM2_pow_2_mem_classSet
  have hord2 : orderOf (matM2 ^ 2) = 19 :=
    orderOf_eq_19_on_order19Pairs (p := (3, 4)) (by rw [order19Pairs_def]; decide)
      matM2_pow_2_mem_classSet
  have htr1 : Matrix.trace matM2.1 = 0 :=
    (mem_classSet_iff_trace_secondCharCoeff.mp matM2_mem_classSet).1
  have htr2 : Matrix.trace (matM2 ^ 2).1 = 3 :=
    (mem_classSet_iff_trace_secondCharCoeff.mp matM2_pow_2_mem_classSet).1
  have hnot_conj : ¬ ∃ g : SL(3, ZMod 7), ∀ i, g * A i * g⁻¹ = B i := by
    rintro ⟨g, hg⟩
    have hconj : IsConj matM2 (matM2 ^ 2) := isConj_iff.mpr ⟨g, hg 0⟩
    have htr := trace_eq_of_isConj hconj
    rw [htr1, htr2] at htr
    exact absurd htr (by decide)
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, matM2_hasNoEigenvalue, hno2,
    orderOf_matM2, hord2, orderOf_matM2.trans hord2.symm, (pow_one matM2).symm,
    (pow_one (matM2 ^ 2)).symm, htr1, htr2, hnot_conj⟩
  · fin_cases i; fin_cases j; exact Commute.refl matM2
  · fin_cases i; exact matM2_hasNoEigenvalue
  · fin_cases i; fin_cases j; exact Commute.refl (matM2 ^ 2)
  · fin_cases i; exact hno2

/-- Refutation of the simultaneous conjugacy claim assuming only equal element orders instead of
conjugate generators `M₁` and `M₂`. -/
theorem not_simultaneous_conjugacy_of_same_order :
    ¬ ∀ {n : ℕ} (A B : Fin n → SL(3, ZMod 7)),
      (∀ i j, Commute (A i) (A j)) →
      (∀ i, HasNoEigenvalue (A i)) →
      (∀ i j, Commute (B i) (B j)) →
      (∀ i, HasNoEigenvalue (B i)) →
      (∃ M₁ M₂ : SL(3, ZMod 7),
        HasNoEigenvalue M₁ ∧
        HasNoEigenvalue M₂ ∧
        orderOf M₁ = orderOf M₂ ∧
        ∃ k₁ k₂ : Fin n → ℕ,
          (∀ i, k₁ i % orderOf M₁ = k₂ i % orderOf M₁) ∧
          (∀ i, A i = M₁ ^ k₁ i) ∧
          (∀ i, B i = M₂ ^ k₂ i)) →
      ∃ g : SL(3, ZMod 7), ∀ i, g * A i * g⁻¹ = B i := by
  intro h
  obtain ⟨hcommA, hnoA, hcommB, hnoB, hM1no, hM2no, _, _, hord, hA0, hB0, _, _, hnot⟩ :=
    simultaneous_conjugacy_same_order_witness
  apply hnot
  apply h (n := 1) ![matM2] ![matM2 ^ 2] hcommA hnoA hcommB hnoB
  refine ⟨matM2, matM2 ^ 2, hM1no, hM2no, hord, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ rfl,
    fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i; exact hA0
  · fin_cases i; exact hB0

/-! ### Erratum 3: Section 5 subgroup-size list and normalizer size -/

/-- The third list printed literally in the Section 5 subgroup-size lemma (missing the factor
of `9`). -/
def literalThirdList : Finset ℕ :=
  {19, 2 ^ 5 * 3 * 19, 7 ^ 3 * 19, 2 ^ 4 * 3 ^ 2 * 7 * 19,
   2 ^ 3 * 3 ^ 3 * 7 ^ 2 * 19, 2 ^ 5 * 3 * 7 ^ 3 * 19}

/-- Definitional formula for `literalThirdList`. -/
lemma literalThirdList_def :
    literalThirdList =
      {19, 2 ^ 5 * 3 * 19, 7 ^ 3 * 19, 2 ^ 4 * 3 ^ 2 * 7 * 19,
       2 ^ 3 * 3 ^ 3 * 7 ^ 2 * 19, 2 ^ 5 * 3 * 7 ^ 3 * 19} := by
  rfl

/-- Union of the three lists literally printed in the Section 5 subgroup-size lemma. -/
def literalUnionList : Finset ℕ :=
  literalThirdList ∪ {3 * 19, 2 ^ 5 * 3 ^ 2 * 19, 7 ^ 3 * 3 * 19, 2 ^ 4 * 3 ^ 3 * 7 * 19}

/-- Definitional formula for `literalUnionList`. -/
lemma literalUnionList_def :
    literalUnionList =
      literalThirdList ∪
        {3 * 19, 2 ^ 5 * 3 ^ 2 * 19, 7 ^ 3 * 3 * 19, 2 ^ 4 * 3 ^ 3 * 7 * 19} := by
  rfl

/-- The whole group `⊤` contains `P` and has cardinality `5630688 ∉ literalUnionList`. -/
theorem not_mem_literalUnionList_top (P : Sylow 19 SL(3, ZMod 7)) :
    (P : Subgroup SL(3, ZMod 7)) ≤ (⊤ : Subgroup SL(3, ZMod 7)) ∧
      Nat.card (⊤ : Subgroup SL(3, ZMod 7)) = 5630688 ∧
      Nat.card (⊤ : Subgroup SL(3, ZMod 7)) ∉ literalUnionList := by
  have hcard : Nat.card (⊤ : Subgroup SL(3, ZMod 7)) = 5630688 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, natCard_SL3F7]
    norm_num
  refine ⟨le_top, hcard, ?_⟩
  rw [hcard, literalUnionList_def, literalThirdList_def]
  decide

/-- The normalizer `N(P)` contains `P`, has cardinality `171 ∉ literalUnionList`, and gives a
Sylow-`19` normalizer inside `H` of size `171 ∉ {19, 57}`. -/
theorem not_mem_literalUnionList_normalizer (P : Sylow 19 SL(3, ZMod 7)) :
    let H := Subgroup.normalizer (P : Subgroup SL(3, ZMod 7))
    (P : Subgroup SL(3, ZMod 7)) ≤ H ∧
      Nat.card H = 171 ∧
      Nat.card H ∉ literalUnionList ∧
      Nat.card H ∉ ({19, 57} : Finset ℕ) ∧
      Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
        Subgroup SL(3, ZMod 7)) ∉ ({19, 57} : Finset ℕ) := by
  intro H
  have hcard : Nat.card H = 171 := by
    change Nat.card (Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) = 171
    rw [natCard_normalizer_sylow19 P]
    norm_num
  have hinf : H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) = H := inf_idem H
  refine ⟨Subgroup.le_normalizer, hcard, ?_, ?_, ?_⟩
  · rw [hcard, literalUnionList_def, literalThirdList_def]
    decide
  · rw [hcard]
    decide
  · rw [hinf, hcard]
    decide

/-! ### Erratum 4: Section 1.3 representative for `[-1, 4]` -/

/-- The `3 × 3` matrix printed in Section 1.3 for `[-1, 4]`. -/
def erratumMatMinus14 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  mat3 0 2 3 0 1 (-1) 1 0 0

/-- Definitional formula for `erratumMatMinus14`. -/
lemma erratumMatMinus14_def :
    erratumMatMinus14 = mat3 0 2 3 0 1 (-1) 1 0 0 := by
  rfl

/-- `erratumMatMinus14` has determinant `2 ≠ 1` and trace `1 ≠ -1` in `ZMod 7`. -/
theorem erratumMatMinus14_det_and_trace :
    erratumMatMinus14.det = 2 ∧
      erratumMatMinus14.det ≠ 1 ∧
      Matrix.trace erratumMatMinus14 = 1 ∧
      Matrix.trace erratumMatMinus14 ≠ (-1 : ZMod 7) := by
  rw [erratumMatMinus14_def, det_mat3, trace_mat3]
  decide

/-- Genuine representative matrix in `SL(3, ZMod 7)` for `[-1, 4]`. -/
def mat64 : SL(3, ZMod 7) :=
  ⟨mat3 0 0 1 1 0 (-4) 0 1 (-1), by rw [det_mat3]; decide⟩

/-- Entrywise formula for `mat64`. -/
lemma coe_mat64 :
    (mat64 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 0 1 1 0 (-4) 0 1 (-1) := by
  rfl

/-- `mat64` belongs to `classSet (-1) 4`. -/
theorem mat64_mem_classSet : mat64 ∈ classSet (-1) 4 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, coe_mat64, trace_mat3, secondCharCoeff_mat3]
  decide

/-- `mat64` has order `57`. -/
theorem orderOf_mat64 : orderOf mat64 = 57 := by
  refine orderOf_eq_57_on_order57Pairs (p := (-1, 4)) ?_ mat64_mem_classSet
  rw [order57Pairs_def]
  decide

/-! ### Erratum 5: Section 4.1 `M ↦ M ^ 11` on all valid `(i, j)` -/

/-- `matM1 ∈ [0, 4]` witnesses that `M ↦ M ^ 11` does not preserve `[0, 4]` and does not invert
`M ↦ M ^ 7` on order-`57` classes, whereas `M ↦ M ^ 49` does. -/
theorem matM1_pow_11_counterexample :
    matM1 ∈ classSet 0 4 ∧
      (0, 4) ∈ validPairs ∧
      matM1 ^ 11 ∈ classSet 0 1 ∧
      matM1 ^ 11 ∉ classSet 0 4 ∧
      (matM1 ^ 7) ^ 11 ≠ matM1 ∧
      matM1 ^ 49 ∈ classSet 0 4 ∧
      (matM1 ^ 7) ^ 49 = matM1 := by
  have hp04 : ((0 : ZMod 7), (4 : ZMod 7)) ∈ validPairs := by rw [validPairs_def]; decide
  have h11_mem : matM1 ^ 11 ∈ classSet 0 1 := by
    rw [matM1_eq_scalarFour_mul_matM2, scalarFour_mul_pow]
    have hs11 : scalarFour ^ 11 = scalarTwo := by
      rw [show (11 : ℕ) = 3 * 3 + 2 from rfl, pow_add, pow_mul, scalarFour_pow_three,
        one_pow, one_mul, pow_two, scalarFour_mul_scalarFour]
    rw [hs11]
    have h01 := scalarTwo_mul_mem_classSet_iff.mpr matM2_pow_11_mem_classSet
    simpa [show (2 : ZMod 7) * 0 = 0 by decide, show (4 : ZMod 7) * 2 = 1 by decide] using h01
  have h11_not : matM1 ^ 11 ∉ classSet 0 4 :=
    Set.disjoint_left.mp (classSet_disjoint (by decide)) h11_mem
  have h77 : (matM1 ^ 7) ^ 11 = matM3 := by
    rw [← pow_mul, show 7 * 11 = 57 + 20 from rfl, pow_add,
      show matM1 ^ 57 = 1 from orderOf_matM1 ▸ pow_orderOf_eq_one matM1, one_mul,
      show (20 : ℕ) = 19 + 1 from rfl, pow_add, matM1_pow_19, pow_one, matM3_def]
  have h77_ne : (matM1 ^ 7) ^ 11 ≠ matM1 := by
    rw [h77]
    intro h
    have hm : matM3 ∈ classSet 0 4 := h ▸ matM1_mem_classSet
    exact Set.disjoint_left.mp (classSet_disjoint (by decide)) matM3_mem_classSet hm
  have h49_mem : matM1 ^ 49 ∈ classSet 0 4 :=
    (pow_49_bijOn_validPairs hp04).mapsTo matM1_mem_classSet
  have h343 : (matM1 ^ 7) ^ 49 = matM1 := by
    rw [← pow_mul, show 7 * 49 = 57 * 6 + 1 from rfl, pow_add, pow_mul,
      show matM1 ^ 57 = 1 from orderOf_matM1 ▸ pow_orderOf_eq_one matM1,
      one_pow, one_mul, pow_one]
  exact ⟨matM1_mem_classSet, hp04, h11_mem, h11_not, h77_ne, h49_mem, h343⟩

/-- `M ↦ M ^ 11` does not map `classSet 0 4` into itself. -/
theorem not_pow_11_mapsTo_classSet_0_4 :
    ¬ Set.MapsTo (fun M : SL(3, ZMod 7) ↦ M ^ 11) (classSet 0 4) (classSet 0 4) := by
  intro h
  exact matM1_pow_11_counterexample.2.2.2.1 (h matM1_mem_classSet)

/-! ### Erratum 6: Printed matrix misprints in Table 1 (`k = 10`) and Table 2 (`k = 8`) -/

/-- The `3 × 3` matrix literally printed for `k = 10` in Table 1 (with `(2, 2)` entry `1`
instead of `-1`). -/
def erratumTable1Pow10 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  mat3 (-1) 1 1 (-2) (-2) 1 1 (-2) 1

/-- Definitional formula for `erratumTable1Pow10`. -/
lemma erratumTable1Pow10_def :
    erratumTable1Pow10 = mat3 (-1) 1 1 (-2) (-2) 1 1 (-2) 1 := by
  rfl

/-- `erratumTable1Pow10` has determinant `2 ≠ 1` and trace `5 ≠ 3` in `ZMod 7`. -/
theorem erratumTable1Pow10_det_and_trace :
    erratumTable1Pow10.det = 2 ∧
      erratumTable1Pow10.det ≠ 1 ∧
      Matrix.trace erratumTable1Pow10 = 5 ∧
      Matrix.trace erratumTable1Pow10 ≠ 3 := by
  rw [erratumTable1Pow10_def, det_mat3, trace_mat3]
  decide

/-- Contrast between the actual matrix `(matM2 ^ 10).1` and the misprinted
`erratumTable1Pow10`. -/
theorem matM2_pow_10_contrast :
    (matM2 ^ 10).1 2 2 = -1 ∧
      erratumTable1Pow10 2 2 = 1 ∧
      (matM2 ^ 10).1.det = 1 ∧
      Matrix.trace (matM2 ^ 10).1 = 3 := by
  refine ⟨?_, ?_, (matM2 ^ 10).2, ?_⟩
  · rw [coe_matM2_pow_10, mat3_22]
  · rw [erratumTable1Pow10_def, mat3_22]
  · rw [coe_matM2_pow_10, trace_mat3]; decide

/-- The `3 × 3` matrix literally printed for `k = 8` in Table 2 (with third row `(1, 0, 0)`
instead of `(-1, 0, -1)`). -/
def erratumTable2Pow8 : Matrix (Fin 3) (Fin 3) (ZMod 7) :=
  mat3 (-1) (-1) 3 0 (-2) 2 1 0 0

/-- Definitional formula for `erratumTable2Pow8`. -/
lemma erratumTable2Pow8_def :
    erratumTable2Pow8 = mat3 (-1) (-1) 3 0 (-2) 2 1 0 0 := by
  rfl

/-- `erratumTable2Pow8` has determinant `4 ≠ 1` and trace `4 ≠ 3` in `ZMod 7`. -/
theorem erratumTable2Pow8_det_and_trace :
    erratumTable2Pow8.det = 4 ∧
      erratumTable2Pow8.det ≠ 1 ∧
      Matrix.trace erratumTable2Pow8 = 4 ∧
      Matrix.trace erratumTable2Pow8 ≠ 3 := by
  rw [erratumTable2Pow8_def, det_mat3, trace_mat3]
  decide

/-- Contrast between the actual matrix `(mat13Table ^ 8).1` and the misprinted
`erratumTable2Pow8`. -/
theorem mat13Table_pow_8_contrast :
    (mat13Table ^ 8).1 2 = ![-1, 0, -1] ∧
      erratumTable2Pow8 2 = ![1, 0, 0] ∧
      (mat13Table ^ 8).1.det = 1 ∧
      Matrix.trace (mat13Table ^ 8).1 = 3 := by
  refine ⟨?_, ?_, (mat13Table ^ 8).2, ?_⟩
  · rw [coe_mat13Table_pow_8]
    ext j
    fin_cases j <;> simp
  · rw [erratumTable2Pow8_def]
    ext j
    fin_cases j <;> simp
  · rw [coe_mat13Table_pow_8, trace_mat3]; decide

/-! ### Erratum 7: Section 7.13 `(b = 1, d = 4)` polynomial misprint -/

/-- The cubic polynomial literally printed in row `(b = 1, d = 4)` of Section 7.13:
`a ^ 3 + 2 * a ^ 2 + 6`. -/
def erratumRow14Poly (a : ZMod 7) : ZMod 7 :=
  a ^ 3 + 2 * a ^ 2 + 6

/-- Definitional formula for `erratumRow14Poly`. -/
lemma erratumRow14Poly_def (a : ZMod 7) :
    erratumRow14Poly a = a ^ 3 + 2 * a ^ 2 + 6 := by
  rfl

/-- The true cubic polynomial for `(b = 1, d = 4)` from `matM1Cubic a 1 4 - 1`:
`a ^ 3 + 2 * a ^ 2 + 6 * a`. -/
def trueRow14Poly (a : ZMod 7) : ZMod 7 :=
  a ^ 3 + 2 * a ^ 2 + 6 * a

/-- Definitional formula for `trueRow14Poly`. -/
lemma trueRow14Poly_def (a : ZMod 7) :
    trueRow14Poly a = a ^ 3 + 2 * a ^ 2 + 6 * a := by
  rfl

/-- Refutation of the printed `(b = 1, d = 4)` cubic `a^3 + 2a^2 + 6` having solutions
`{0, 2, 3}`: `0, 2, 3` evaluate it to `6, 1, 2 ≠ 0` (its sole root is `6`), whereas the true
cubic `a^3 + 2a^2 + 6a` matches `matM1Cubic a 1 4 - 1` and has roots `{0, 2, 3}`. -/
theorem erratumRow14Poly_disproof :
    (∀ a : ZMod 7, matM1Cubic a 1 4 - 1 = trueRow14Poly a) ∧
      centralizerRowSolutions 1 4 = {0, 2, 3} ∧
      (Finset.univ.filter fun a : ZMod 7 ↦ trueRow14Poly a = 0) = {0, 2, 3} ∧
      erratumRow14Poly 0 = 6 ∧
      erratumRow14Poly 2 = 1 ∧
      erratumRow14Poly 3 = 2 ∧
      (Finset.univ.filter fun a : ZMod 7 ↦ erratumRow14Poly a = 0) = {6} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [matM1Cubic_def, trueRow14Poly_def]; decide
  · simp only [centralizerRowSolutions_def, matM1Cubic_def]; decide
  · simp only [trueRow14Poly_def]; decide
  · rw [erratumRow14Poly_def]; decide
  · rw [erratumRow14Poly_def]; decide
  · rw [erratumRow14Poly_def]; decide
  · simp only [erratumRow14Poly_def]; decide

/-! ### Erratum 8: Section 5 conjugate intersection and order-`57` avoidance prose -/

private def jordan3 : SL(3, ZMod 7) :=
  ⟨mat3 1 1 0 0 1 1 0 0 1, by rw [det_mat3]; decide⟩

private lemma conj_jordan3_mem_blockUpperTriangular (h : SL(3, ZMod 7))
    (hm : h * jordan3 * h⁻¹ ∈ blockUpperTriangular) : h ∈ blockUpperTriangular := by
  let M := h * jordan3 * h⁻¹
  let μ : ZMod 7 := M.1 0 0
  have heig : M.1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) = μ • ![1, 0, 0] :=
    e1_eigenvector_of_mem_blockUpperTriangular hm
  let v : Fin 3 → ZMod 7 := (h⁻¹).1 *ᵥ ![1, 0, 0]
  have hv_eq : jordan3.1 *ᵥ v = μ • v := by
    have hmul : jordan3 = h⁻¹ * M * h := by dsimp [M]; group
    calc jordan3.1 *ᵥ v
        = (h⁻¹ * M * h).1 *ᵥ ((h⁻¹).1 *ᵥ ![1, 0, 0]) := by rw [← hmul]
      _ = ((h⁻¹ * M * h) * h⁻¹).1 *ᵥ ![1, 0, 0] := by
          symm
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
      _ = (h⁻¹ * M).1 *ᵥ ![1, 0, 0] := by simp [mul_assoc]
      _ = (h⁻¹).1 *ᵥ (M.1 *ᵥ ![1, 0, 0]) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
      _ = (h⁻¹).1 *ᵥ (μ • ![1, 0, 0]) := by rw [heig]
      _ = μ • v := by rw [Matrix.mulVec_smul]
  have hc0 : v 0 + v 1 = μ * v 0 := by
    simpa [jordan3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_eq 0
  have hc1 : v 1 + v 2 = μ * v 1 := by
    simpa [jordan3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_eq 1
  have hc2 : v 2 = μ * v 2 := by
    simpa [jordan3, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hv_eq 2
  have hv2 : v 2 = 0 := by
    by_contra h2
    have hμ : μ = 1 := mul_right_cancel₀ h2 (by linear_combination -hc2)
    rw [hμ, one_mul] at hc1
    exact h2 (by linear_combination hc1)
  have hv1 : v 1 = 0 := by
    by_contra h1
    rw [hv2, add_zero] at hc1
    have hμ : μ = 1 := mul_right_cancel₀ h1 (by linear_combination -hc1)
    rw [hμ, one_mul] at hc0
    exact h1 (by linear_combination hc0)
  have hinv_mem : h⁻¹ ∈ blockUpperTriangular := by
    rw [mem_blockUpperTriangular_iff]
    refine ⟨?_, ?_⟩
    · simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv1
    · simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hv2
  simpa using blockUpperTriangular.inv_mem hinv_mem

private lemma conj_blockUpperTriangular_eq_iff (g₁ g₂ : SL(3, ZMod 7)) :
    Subgroup.map (MulAut.conj g₁).toMonoidHom blockUpperTriangular =
      Subgroup.map (MulAut.conj g₂).toMonoidHom blockUpperTriangular ↔
      g₂⁻¹ * g₁ ∈ blockUpperTriangular := by
  constructor
  · intro heq
    have hj_mem : jordan3 ∈ blockUpperTriangular := by
      rw [mem_blockUpperTriangular_iff]; simp [jordan3]
    have h1 : MulAut.conj g₁ jordan3 ∈
        Subgroup.map (MulAut.conj g₁).toMonoidHom blockUpperTriangular :=
      ⟨jordan3, hj_mem, rfl⟩
    rw [heq] at h1
    rcases h1 with ⟨y, hy, hy_eq⟩
    have hconj : (g₂⁻¹ * g₁) * jordan3 * (g₂⁻¹ * g₁)⁻¹ = y := by
      have h' : g₂ * y * g₂⁻¹ = g₁ * jordan3 * g₁⁻¹ := by
        simpa [MulAut.conj_apply] using hy_eq
      calc (g₂⁻¹ * g₁) * jordan3 * (g₂⁻¹ * g₁)⁻¹
          = g₂⁻¹ * (g₁ * jordan3 * g₁⁻¹) * g₂ := by group
        _ = g₂⁻¹ * (g₂ * y * g₂⁻¹) * g₂ := by rw [← h']
        _ = y := by group
    exact conj_jordan3_mem_blockUpperTriangular (g₂⁻¹ * g₁) (hconj ▸ hy)
  · intro h
    ext x
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(g₂⁻¹ * g₁) * y * (g₂⁻¹ * g₁)⁻¹, ?_, by group⟩
      exact blockUpperTriangular.mul_mem
        (blockUpperTriangular.mul_mem h hy) (blockUpperTriangular.inv_mem h)
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(g₂⁻¹ * g₁)⁻¹ * y * (g₂⁻¹ * g₁), ?_, by group⟩
      exact blockUpperTriangular.mul_mem
        (blockUpperTriangular.mul_mem (blockUpperTriangular.inv_mem h) hy) h

private lemma first_col_proportional_of_mem_blockUpperTriangular {g₁ g₂ : SL(3, ZMod 7)}
    (h : g₂⁻¹ * g₁ ∈ blockUpperTriangular) :
    ∃ c : ZMod 7, ∀ i : Fin 3, g₁.1 i 0 = c * g₂.1 i 0 := by
  have heig : (g₂⁻¹ * g₁).1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) =
      ((g₂⁻¹ * g₁).1 0 0) • ![1, 0, 0] :=
    e1_eigenvector_of_mem_blockUpperTriangular h
  refine ⟨(g₂⁻¹ * g₁).1 0 0, fun i ↦ ?_⟩
  have hmul : g₁.1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7) =
      ((g₂⁻¹ * g₁).1 0 0) • (g₂.1 *ᵥ ![1, 0, 0]) := by
    calc g₁.1 *ᵥ (![1, 0, 0] : Fin 3 → ZMod 7)
        = (g₂ * (g₂⁻¹ * g₁)).1 *ᵥ ![1, 0, 0] := by simp
      _ = g₂.1 *ᵥ ((g₂⁻¹ * g₁).1 *ᵥ ![1, 0, 0]) := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
      _ = g₂.1 *ᵥ (((g₂⁻¹ * g₁).1 0 0) • ![1, 0, 0]) := by rw [heig]
      _ = ((g₂⁻¹ * g₁).1 0 0) • (g₂.1 *ᵥ ![1, 0, 0]) := Matrix.mulVec_smul _ _ _
  have hi := congrFun hmul i
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hi

/-- Diagonal matrix `diag(3, 3, 4)` in `SL(3, ZMod 7)`, fixing `9` lines in `(ZMod 7)^3`. -/
def diag334 : SL(3, ZMod 7) :=
  ⟨mat3 3 0 0 0 3 0 0 0 4, by rw [det_mat3]; decide⟩

/-- Entrywise formula for `diag334`. -/
lemma coe_diag334 :
    (diag334 : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 3 0 0 0 3 0 0 0 4 := by
  rfl

private def diagConjElem (k : Fin 9) : SL(3, ZMod 7) :=
  if k.1 < 7 then ⟨mat3 1 0 0 (k.1 : ZMod 7) 1 0 0 0 1, by rw [det_mat3]; ring⟩
  else if k.1 = 7 then ⟨mat3 0 (-1) 0 1 0 0 0 0 1, by rw [det_mat3]; decide⟩
  else ⟨mat3 0 1 0 0 0 1 1 0 0, by rw [det_mat3]; decide⟩

private def diagConjInv (k : Fin 9) : SL(3, ZMod 7) :=
  if k.1 < 7 then ⟨mat3 1 0 0 (-(k.1 : ZMod 7)) 1 0 0 0 1, by rw [det_mat3]; ring⟩
  else if k.1 = 7 then ⟨mat3 0 1 0 (-1) 0 0 0 0 1, by rw [det_mat3]; decide⟩
  else ⟨mat3 0 0 1 1 0 0 0 1 0, by rw [det_mat3]; decide⟩

private lemma diagConjElem_inv (k : Fin 9) : (diagConjElem k)⁻¹ = diagConjInv k := by
  apply inv_eq_of_mul_eq_one_left
  refine Subtype.ext ?_
  have hmul :
      ((diagConjInv k * diagConjElem k : SL(3, ZMod 7)) :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      ((1 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    by_cases h7 : k.1 < 7
    · fin_cases i <;> fin_cases j <;>
        simp [diagConjInv, diagConjElem, h7, Matrix.mul_apply, Fin.sum_univ_three]
    · by_cases heq : k.1 = 7
      · fin_cases i <;> fin_cases j <;>
          simp [diagConjInv, diagConjElem, heq, Matrix.mul_apply, Fin.sum_univ_three]
      · fin_cases i <;> fin_cases j <;>
          simp [diagConjInv, diagConjElem, h7, heq, Matrix.mul_apply, Fin.sum_univ_three]
  exact hmul

private def diagConjCol (k : Fin 9) : Fin 3 → ZMod 7 :=
  if k.1 < 7 then ![1, (k.1 : ZMod 7), 0]
  else if k.1 = 7 then ![0, 1, 0]
  else ![0, 0, 1]

private lemma diagConjElem_col (k : Fin 9) (i : Fin 3) :
    (diagConjElem k).1 i 0 = diagConjCol k i := by
  by_cases h7 : k.1 < 7
  · fin_cases i <;> simp [diagConjElem, diagConjCol, h7]
  · by_cases heq : k.1 = 7
    · fin_cases i <;> simp [diagConjElem, diagConjCol, heq]
    · fin_cases i <;> simp [diagConjElem, diagConjCol, h7, heq]

private lemma diagConjCol_eq_of_smul :
    ∀ k₁ k₂ : Fin 9,
      (∃ c : ZMod 7, ∀ i : Fin 3, diagConjCol k₁ i = c * diagConjCol k₂ i) → k₁ = k₂ := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> (revert h; decide)

/-- `diag334 ≠ 1` lies in `9` pairwise distinct conjugates of `blockUpperTriangular`, refuting
the Section 5 remark that conjugates intersect nontrivially at most `3` at a time. -/
theorem diag334_mem_nine_conjugates :
    diag334 ≠ 1 ∧
      ∃ f : Fin 9 → Subgroup SL(3, ZMod 7),
        Function.Injective f ∧
          (∀ k, ∃ g : SL(3, ZMod 7),
            f k = Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular) ∧
          (∀ k, diag334 ∈ f k) := by
  refine ⟨?_, fun k ↦ Subgroup.map (MulAut.conj (diagConjElem k)).toMonoidHom blockUpperTriangular,
    ?_, fun k ↦ ⟨diagConjElem k, rfl⟩, ?_⟩
  · intro h
    have h0 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 0) h
    rw [coe_diag334, Matrix.SpecialLinearGroup.coe_one] at h0
    simp only [mat3_00, Matrix.one_apply_eq] at h0
    exact (by decide : (3 : ZMod 7) ≠ 1) h0
  · intro k₁ k₂ heq
    rw [conj_blockUpperTriangular_eq_iff] at heq
    obtain ⟨c, hc⟩ := first_col_proportional_of_mem_blockUpperTriangular heq
    simp_rw [diagConjElem_col] at hc
    exact diagConjCol_eq_of_smul k₁ k₂ ⟨c, hc⟩
  · intro k
    refine ⟨(diagConjElem k)⁻¹ * diag334 * diagConjElem k, ?_,
      by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    change (diagConjElem k)⁻¹ * diag334 * diagConjElem k ∈ blockUpperTriangular
    rw [mem_blockUpperTriangular_iff, diagConjElem_inv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    by_cases h7 : k.1 < 7
    · simp [diagConjInv, diag334, diagConjElem, h7, Matrix.mul_apply, Fin.sum_univ_three]
      ring
    · by_cases heq : k.1 = 7
      · simp [diagConjInv, diag334, diagConjElem, heq, Matrix.mul_apply, Fin.sum_univ_three]
      · simp [diagConjInv, diag334, diagConjElem, h7, heq, Matrix.mul_apply, Fin.sum_univ_three]

/-- Upper-triangular transvection `I + E₀₁` in `SL(3, ZMod 7)`. -/
def unipotentTransvection : SL(3, ZMod 7) :=
  ⟨mat3 1 1 0 0 1 0 0 0 1, by rw [det_mat3]; decide⟩

/-- Entrywise formula for `unipotentTransvection`. -/
lemma coe_unipotentTransvection :
    (unipotentTransvection : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 1 0 0 1 0 0 0 1 := by
  rfl

private def uniConjElem (k : Fin 8) : SL(3, ZMod 7) :=
  if k.1 < 7 then ⟨mat3 1 0 0 0 1 0 (k.1 : ZMod 7) 0 1, by rw [det_mat3]; ring⟩
  else ⟨mat3 0 1 0 0 0 1 1 0 0, by rw [det_mat3]; decide⟩

private def uniConjInv (k : Fin 8) : SL(3, ZMod 7) :=
  if k.1 < 7 then ⟨mat3 1 0 0 0 1 0 (-(k.1 : ZMod 7)) 0 1, by rw [det_mat3]; ring⟩
  else ⟨mat3 0 0 1 1 0 0 0 1 0, by rw [det_mat3]; decide⟩

private lemma uniConjElem_inv (k : Fin 8) : (uniConjElem k)⁻¹ = uniConjInv k := by
  apply inv_eq_of_mul_eq_one_left
  refine Subtype.ext ?_
  have hmul :
      ((uniConjInv k * uniConjElem k : SL(3, ZMod 7)) :
        Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      ((1 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    by_cases h7 : k.1 < 7
    · fin_cases i <;> fin_cases j <;>
        simp [uniConjInv, uniConjElem, h7, Matrix.mul_apply, Fin.sum_univ_three]
    · fin_cases i <;> fin_cases j <;>
        simp [uniConjInv, uniConjElem, h7, Matrix.mul_apply, Fin.sum_univ_three]
  exact hmul

private def uniConjCol (k : Fin 8) : Fin 3 → ZMod 7 :=
  if k.1 < 7 then ![1, 0, (k.1 : ZMod 7)]
  else ![0, 0, 1]

private lemma uniConjElem_col (k : Fin 8) (i : Fin 3) :
    (uniConjElem k).1 i 0 = uniConjCol k i := by
  by_cases h7 : k.1 < 7
  · fin_cases i <;> simp [uniConjElem, uniConjCol, h7]
  · fin_cases i <;> simp [uniConjElem, uniConjCol, h7]

private lemma uniConjCol_eq_of_smul :
    ∀ k₁ k₂ : Fin 8,
      (∃ c : ZMod 7, ∀ i : Fin 3, uniConjCol k₁ i = c * uniConjCol k₂ i) → k₁ = k₂ := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> (revert h; decide)

/-- `unipotentTransvection ≠ 1` is not diagonalizable over `ZMod 7`, yet lies in `8` pairwise
distinct conjugates of `blockUpperTriangular`. -/
theorem unipotentTransvection_not_diagonalizable_and_mem_eight_conjugates :
    unipotentTransvection ≠ 1 ∧
      (¬ ∃ P : GL (Fin 3) (ZMod 7),
        ∀ i j : Fin 3, i ≠ j → (P.1 * unipotentTransvection.1 * P⁻¹.1) i j = 0) ∧
      ∃ f : Fin 8 → Subgroup SL(3, ZMod 7),
        Function.Injective f ∧
          (∀ k, ∃ g : SL(3, ZMod 7),
            f k = Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular) ∧
          (∀ k, unipotentTransvection ∈ f k) := by
  refine ⟨?_, ?_,
    fun k ↦ Subgroup.map (MulAut.conj (uniConjElem k)).toMonoidHom blockUpperTriangular,
    ?_, fun k ↦ ⟨uniConjElem k, rfl⟩, ?_⟩
  · intro h
    have h0 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h
    rw [coe_unipotentTransvection, Matrix.SpecialLinearGroup.coe_one] at h0
    simp only [mat3_01, Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h0
    exact (by decide : (1 : ZMod 7) ≠ 0) h0
  · rintro ⟨P, hdiag⟩
    let U : Matrix (Fin 3) (Fin 3) (ZMod 7) := unipotentTransvection.1
    let D : Matrix (Fin 3) (Fin 3) (ZMod 7) := P.1 * U * P⁻¹.1
    have hN2 : (U - 1) ^ 2 = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [U, coe_unipotentTransvection, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    have hPP : P.1 * P⁻¹.1 = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have hPP' : P⁻¹.1 * P.1 = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one]
    have hDsub : D - 1 = P.1 * (U - 1) * P⁻¹.1 := by
      calc D - 1 = P.1 * U * P⁻¹.1 - P.1 * 1 * P⁻¹.1 := by rw [mul_one, hPP]
        _ = P.1 * (U - 1) * P⁻¹.1 := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
    have hD2 : (D - 1) ^ 2 = 0 := by
      calc (D - 1) ^ 2 = (P.1 * (U - 1) * P⁻¹.1) * (P.1 * (U - 1) * P⁻¹.1) := by
            rw [hDsub, pow_two]
        _ = P.1 * ((U - 1) * (P⁻¹.1 * P.1) * (U - 1)) * P⁻¹.1 := by
            simp only [Matrix.mul_assoc]
        _ = P.1 * ((U - 1) ^ 2) * P⁻¹.1 := by rw [hPP', mul_one, ← pow_two]
        _ = 0 := by rw [hN2, Matrix.mul_zero, Matrix.zero_mul]
    have hDsub_off : ∀ i j : Fin 3, i ≠ j → (D - 1) i j = 0 := fun i j hij ↦ by
      have hDij : D i j = 0 := hdiag i j hij
      rw [Matrix.sub_apply, hDij, Matrix.one_apply_ne hij, sub_zero]
    have hDsub_diag : ∀ i : Fin 3, (D - 1) i i = 0 := fun i ↦ by
      have hsq : ((D - 1) ^ 2 : Matrix (Fin 3) (Fin 3) (ZMod 7)) i i = 0 :=
        congrFun (congrFun hD2 i) i
      rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single i] at hsq
      · exact mul_self_eq_zero.mp (by simpa using hsq)
      · intro k _ hki
        rw [hDsub_off i k hki.symm, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hD1 : D = 1 := by
      rw [← sub_eq_zero]
      ext i j
      by_cases hij : i = j
      · subst hij; exact hDsub_diag i
      · exact hDsub_off i j hij
    have hU1 : U = 1 := by
      calc U = (P⁻¹.1 * P.1) * U * (P⁻¹.1 * P.1) := by rw [hPP', one_mul, mul_one]
        _ = P⁻¹.1 * D * P.1 := by dsimp [D]; simp only [Matrix.mul_assoc]
        _ = P⁻¹.1 * P.1 := by rw [hD1, Matrix.mul_one]
        _ = 1 := hPP'
    have h01 : U 0 1 = 0 := by rw [hU1]; simp
    have h01' : U 0 1 = 1 := by dsimp [U]; rw [coe_unipotentTransvection, mat3_01]
    exact (by decide : (1 : ZMod 7) ≠ 0) (h01'.symm.trans h01)
  · intro k₁ k₂ heq
    rw [conj_blockUpperTriangular_eq_iff] at heq
    obtain ⟨c, hc⟩ := first_col_proportional_of_mem_blockUpperTriangular heq
    simp_rw [uniConjElem_col] at hc
    exact uniConjCol_eq_of_smul k₁ k₂ ⟨c, hc⟩
  · intro k
    refine ⟨(uniConjElem k)⁻¹ * unipotentTransvection * uniConjElem k, ?_,
      by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
    change (uniConjElem k)⁻¹ * unipotentTransvection * uniConjElem k ∈ blockUpperTriangular
    rw [mem_blockUpperTriangular_iff, uniConjElem_inv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    by_cases h7 : k.1 < 7
    · simp [uniConjInv, unipotentTransvection, uniConjElem, h7,
        Matrix.mul_apply, Fin.sum_univ_three]
    · simp [uniConjInv, unipotentTransvection, uniConjElem, h7,
        Matrix.mul_apply, Fin.sum_univ_three]

/-- The block upper triangular subgroup has `57` distinct conjugates in `SL(3, ZMod 7)`, and
`(1 : SL(3, ZMod 7))` belongs to every one of them. -/
theorem one_mem_all_57_conjugates_blockUpperTriangular :
    (Set.range (fun g : SL(3, ZMod 7) ↦
      Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular)).ncard = 57 ∧
      ∀ H ∈ Set.range (fun g : SL(3, ZMod 7) ↦
        Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular),
        (1 : SL(3, ZMod 7)) ∈ H := by
  let conjB (g : SL(3, ZMod 7)) : Subgroup SL(3, ZMod 7) :=
    Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular
  let q : SL(3, ZMod 7) ⧸ blockUpperTriangular → Subgroup SL(3, ZMod 7) :=
    Quotient.lift conjB fun g₁ g₂ h ↦
      (conj_blockUpperTriangular_eq_iff g₁ g₂).mpr
        (by simpa using blockUpperTriangular.inv_mem (QuotientGroup.leftRel_apply.mp h))
  have hq_inj : Function.Injective q := by
    refine Quotient.ind₂ fun g₁ g₂ heq ↦ ?_
    apply Quotient.sound
    change QuotientGroup.leftRel blockUpperTriangular g₁ g₂
    rw [QuotientGroup.leftRel_apply]
    have hmem := (conj_blockUpperTriangular_eq_iff g₁ g₂).mp heq
    simpa using blockUpperTriangular.inv_mem hmem
  have hrange : Set.range conjB = Set.range q := by
    ext H
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨QuotientGroup.mk g, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn with
      | _ g => exact ⟨g, rfl⟩
  have hnc : (Set.range conjB).ncard = 57 := by
    rw [hrange, ← Nat.card_coe_set_eq (Set.range q),
      Nat.card_congr (Equiv.ofInjective q hq_inj).symm]
    have hmul : blockUpperTriangular.index * Nat.card blockUpperTriangular =
        Nat.card SL(3, ZMod 7) := Subgroup.index_mul_card blockUpperTriangular
    rw [Subgroup.index_eq_card, natCard_blockUpperTriangular, natCard_SL3F7] at hmul
    exact Nat.mul_right_cancel (by norm_num) (hmul.trans (by norm_num))
  exact ⟨hnc, fun H ⟨_, hH⟩ ↦ hH ▸ Subgroup.one_mem _⟩

/-- Every subgroup `H` of `SL(3, ZMod 7)` of cardinality `57` intersects at least one
conjugate of `blockUpperTriangular` nontrivially, refuting the Section 5 remark that order-`57`
subgroups avoid all conjugates of `blockUpperTriangular`. -/
theorem exists_mem_conj_blockUpperTriangular_of_natCard_eq_57
    {H : Subgroup SL(3, ZMod 7)} (hH : Nat.card H = 57) :
    ∃ g : SL(3, ZMod 7), ∃ x ∈ H, x ≠ 1 ∧
      x ∈ Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Q : Sylow 3 H := Classical.arbitrary _
  have hfac : (Nat.card H).factorization 3 = 1 := by
    rw [hH, show (57 : ℕ) = 3 * 19 from by decide,
      Nat.factorization_mul (by decide) (by decide)]
    have hp3 : Nat.Prime 3 := by decide
    have hp19 : Nat.Prime 19 := by decide
    simp [hp3.factorization, hp19.factorization]
  have hQcard : Nat.card Q = 3 := by
    rw [Q.card_eq_multiplicity, hfac, pow_one]
  have ⟨y, hy1⟩ : ∃ y : Q, y ≠ 1 := by
    by_contra h
    push Not at h
    let _ : Unique Q := ⟨⟨1⟩, h⟩
    have h1 : Nat.card Q = 1 := Nat.card_unique
    omega
  have hord_dvd : orderOf y ∣ 3 := by
    have h : orderOf y ∣ Nat.card Q := orderOf_dvd_natCard (x := y)
    change orderOf y ∣ Nat.card (Q : Subgroup H) at h
    rwa [hQcard] at h
  have hordQ : orderOf y = 3 := by
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime 3)).mp hord_dvd with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hy1
    · exact h3
  have hordH : orderOf (y : H) = 3 := by
    simpa [Subgroup.orderOf_mk] using hordQ
  have hordSL : orderOf ((y : H) : SL(3, ZMod 7)) = 3 := by
    simpa [Subgroup.orderOf_mk] using hordH
  have hne1 : ((y : H) : SL(3, ZMod 7)) ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hordSL
    omega
  have hnot : ¬ HasNoEigenvalue ((y : H) : SL(3, ZMod 7)) := fun hno ↦
    (orderOf_ne_one_and_ne_three_of_hasNoEigenvalue hno).2 hordSL
  obtain ⟨g, hg⟩ :=
    (not_hasNoEigenvalue_iff_exists_conj_mem_blockUpperTriangular ((y : H) : SL(3, ZMod 7))).mp
      hnot
  refine ⟨g⁻¹, ((y : H) : SL(3, ZMod 7)), (y : H).2, hne1, ?_⟩
  refine ⟨g * ((y : H) : SL(3, ZMod 7)) * g⁻¹, hg, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

/-- The order-`57` cyclic subgroup `Subgroup.zpowers matM1` meets every conjugate of
`blockUpperTriangular` in `scalarFour ≠ 1`. -/
theorem zpowers_matM1_nontrivial_inter_all_conjugates :
    Nat.card (Subgroup.zpowers matM1) = 57 ∧
      ∀ g : SL(3, ZMod 7),
        scalarFour ∈ Subgroup.zpowers matM1 ⊓
          Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular ∧
          scalarFour ≠ 1 := by
  have hcard : Nat.card (Subgroup.zpowers matM1) = 57 := by
    rw [Nat.card_zpowers, orderOf_matM1]
  refine ⟨hcard, fun g ↦ ⟨⟨?_, ?_⟩, scalarFour_ne_one⟩⟩
  · exact ⟨19, by simp [matM1_pow_19]⟩
  · refine ⟨scalarFour, ?_, ?_⟩
    · change scalarFour ∈ blockUpperTriangular
      rw [mem_blockUpperTriangular_iff]
      simp
    · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, (commute_scalarFour g).symm.eq]
      simp [mul_assoc]

end Papers.arxiv_2303_14393
