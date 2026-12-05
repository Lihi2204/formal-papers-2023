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
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.GroupSizes
public import Papers.arxiv_2303_14393.CharPolyAndScaling
public import Papers.arxiv_2303_14393.EigenvaluesExt
public import Papers.arxiv_2303_14393.ConjugacyPrelims

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Classification of Eigenvalue-Less Conjugacy Classes in `SL(3, ZMod 7)`

This module formalizes the power table of `matM2`, explicit orders and `19`-th powers of the
representative matrices, uniform cardinality across the `18` irreducible pairs, construction of
the `18` conjugacy classes, characterization of elements of order `19` and `57`, the exact count
of Sylow `19`-subgroups, identification of the `18` sets `[i, j]` with conjugacy classes of size
`2^5 * 3^2 * 7^3`, the trace-table counts, and the repaired conjugacy-class overview theorem from
arXiv:2303.14393v1, all under standard Lean axioms.

## Main declarations

- `coe_matM2_pow_1`..`coe_matM2_pow_20`, `matM2_pow_19`, `matM2_pow_20`, `orderOf_matM2`,
  `matM2_pow_1_mem_classSet`..`matM2_pow_20_mem_classSet`, `one_mem_classSet_3_3`:
  the `20`-power table of `matM2`.
- `matM1_pow_19`, `orderOf_matM1`, `matM3_pow_19`, `orderOf_matM3`, `mat10_pow_19`,
  `orderOf_mat10`, `mat13_pow_19`, `orderOf_mat13`, `mat15_pow_19`, `orderOf_mat15`,
  `mat62_pow_19`, `orderOf_mat62`: explicit orders and `19`-th powers.
- `ncard_classSet_eq_of_mem_validPairs`, `exists_pow_mem_conjClass_of_orderOf_19`,
  `conjClass_subset_classSet_of_hasNoEigenvalue`, `repOfPair`, `repOfPair_def`,
  `repOfPair_mem_classSet`, `ncard_conjClass_repOfPair`, `distinctConjClasses_threePairs`,
  `distinctConjClasses_fivePairs`, `distinctConjClasses_tenPairs`,
  `distinctConjClasses_eighteenPairs`.
- `orderOf_eq_19_on_order19Pairs`, `orderOf_eq_57_on_order57Pairs`,
  `orderOf_eq_19_or_57_on_validPairs`, `orderOf_eq_19_or_57_of_noEigen`,
  `hasNoEigenvalue_of_orderOf_eq_19`, `hasNoEigenvalue_of_orderOf_eq_57`,
  `orderOf_eq_19_or_57_iff_hasNoEigenvalue`.
- `ncard_order19_eq_18_mul_sylow19`, `ncard_order19_or_57_eq_54_mul_sylow19`,
  `natCard_sylow19_eq`, `classSet_eq_conjClass_carrier_of_mem_validPairs`,
  `ncard_classSet_eq_of_mem_validPairs_val`, `ncard_noEigen_conjClasses_eq`,
  `ncard_conjClass_and_centralizer_of_hasNoEigenvalue`, `ncard_noEigenSet_eq`,
  `ncard_traceNoEigenSet_vals`, and `conjClassOverview`.
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

private lemma mat3_mul (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃
    b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ : ZMod 7) :
    mat3 a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ a₂₃ a₃₁ a₃₂ a₃₃ *
      mat3 b₁₁ b₁₂ b₁₃ b₂₁ b₂₂ b₂₃ b₃₁ b₃₂ b₃₃ =
    mat3
      (a₁₁ * b₁₁ + a₁₂ * b₂₁ + a₁₃ * b₃₁)
      (a₁₁ * b₁₂ + a₁₂ * b₂₂ + a₁₃ * b₃₂)
      (a₁₁ * b₁₃ + a₁₂ * b₂₃ + a₁₃ * b₃₃)
      (a₂₁ * b₁₁ + a₂₂ * b₂₁ + a₂₃ * b₃₁)
      (a₂₁ * b₁₂ + a₂₂ * b₂₂ + a₂₃ * b₃₂)
      (a₂₁ * b₁₃ + a₂₂ * b₂₃ + a₂₃ * b₃₃)
      (a₃₁ * b₁₁ + a₃₂ * b₂₁ + a₃₃ * b₃₁)
      (a₃₁ * b₁₂ + a₃₂ * b₂₂ + a₃₃ * b₃₂)
      (a₃₁ * b₁₃ + a₃₂ * b₂₃ + a₃₃ * b₃₃) := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma mat3_diag_eq_scalar {x y : ZMod 7} (h : x = y) :
    mat3 x 0 0 0 x 0 0 0 x = Matrix.scalar (Fin 3) y := by
  subst h
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.scalar_apply,
      Matrix.diagonal_apply, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12,
      mat3_20, mat3_21, mat3_22] <;>
    split_ifs with hij <;> first | rfl | exact absurd hij (by decide)

private lemma mcs {M : SL(3, ZMod 7)} {a b c d e f g h i t s : ZMod 7}
    (hM : (M : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 a b c d e f g h i)
    (ht : a + e + i = t := by decide)
    (hs : a * e + e * i + a * i - c * g - b * d - f * h = s := by decide) :
    M ∈ classSet t s := by
  rw [mem_classSet_iff_trace_secondCharCoeff, hM, trace_mat3, secondCharCoeff_mat3]
  exact ⟨ht, hs⟩

private lemma mat3_pow_19_of_chain {A A2 A4 A8 A16 A18 A19 : Matrix (Fin 3) (Fin 3) (ZMod 7)}
    (h2 : A * A = A2 := by rw [mat3_mul]; congr 1)
    (h4 : A2 * A2 = A4 := by rw [mat3_mul]; congr 1)
    (h8 : A4 * A4 = A8 := by rw [mat3_mul]; congr 1)
    (h16 : A8 * A8 = A16 := by rw [mat3_mul]; congr 1)
    (h18 : A16 * A2 = A18 := by rw [mat3_mul]; congr 1)
    (h19 : A18 * A = A19 := by rw [mat3_mul]; congr 1) : A ^ 19 = A19 := by
  have e2 : A ^ 2 = A2 := by rw [pow_two, h2]
  have e4 : A ^ 4 = A4 := by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, e2, h4]
  have e8 : A ^ 8 = A8 := by rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add, e4, h8]
  have e16 : A ^ 16 = A16 := by rw [show (16 : ℕ) = 8 + 8 from rfl, pow_add, e8, h16]
  have e18 : A ^ 18 = A18 := by rw [show (18 : ℕ) = 16 + 2 from rfl, pow_add, e16, e2, h18]
  rw [show (19 : ℕ) = 18 + 1 from rfl, pow_add, pow_one, e18, h19]

/-! ### Power table of `matM2` -/

/-- Matrix entries of `matM2 ^ 1` through `matM2 ^ 19`. -/
theorem coe_matM2_pow_1 :
    ((matM2 ^ 1 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 2 (-1) 0 0 2 2 0 0 := by rw [pow_one, coe_matM2]
theorem coe_matM2_pow_2 :
    ((matM2 ^ 2 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-2) 0 (-3) (-3) 0 0 0 (-3) (-2) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_1, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_3 :
    ((matM2 ^ 3 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 3 2 0 1 3 3 0 1 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_2, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_4 :
    ((matM2 ^ 4 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-3) 2 (-2) (-1) 0 2 2 (-1) (-3) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_3, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_5 :
    ((matM2 ^ 5 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 3 1 0 (-3) (-2) 1 1 (-3) 3 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_4, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_6 :
    ((matM2 ^ 6 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 (-1) (-1) 2 1 (-1) (-1) 2 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_5, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_7 :
    ((matM2 ^ 7 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-2) 0 (-2) (-2) (-3) 0 0 (-2) (-2) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_6, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_8 :
    ((matM2 ^ 8 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 3 3 2 0 3 3 3 0 3 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_7, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_9 :
    ((matM2 ^ 9 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-3) (-1) 3 (-1) 0 (-1) (-1) (-1) (-3) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_8, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_10 :
    ((matM2 ^ 10 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-1) 1 1 (-2) (-2) 1 1 (-2) (-1) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_9, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_11 :
    ((matM2 ^ 11 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 2 (-2) 3 2 3 (-2) (-2) 2 2 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_10, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_12 :
    ((matM2 ^ 12 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-1) (-3) 1 3 (-3) (-3) (-3) 3 (-1) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_11, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_13 :
    ((matM2 ^ 13 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 2 (-2) 2 1 (-1) (-2) (-2) 1 2 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_12, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_14 :
    ((matM2 ^ 14 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-3) (-3) 1 3 2 (-3) (-3) 3 (-3) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_13, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_15 :
    ((matM2 ^ 15 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 2 1 (-3) 1 (-1) 1 1 1 2 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_14, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_16 :
    ((matM2 ^ 16 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 (-3) 0 2 2 (-3) (-3) 2 1 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_15, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_17 :
    ((matM2 ^ 17 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 2 0 1 (-3) 2 2 1 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_16, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_18 :
    ((matM2 ^ 18 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 0 (-3) (-3) 2 0 0 (-3) 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_17, coe_matM2, mat3_mul]; congr 1
theorem coe_matM2_pow_19 :
    ((matM2 ^ 19 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 0 0 0 1 0 0 0 1 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_matM2_pow_18, coe_matM2, mat3_mul]; congr 1

/-- `matM2 ^ 19 = 1` in `SL(3, ZMod 7)`. -/
theorem matM2_pow_19 : matM2 ^ 19 = 1 := by
  apply Subtype.ext
  rw [coe_matM2_pow_19, SpecialLinearGroup.coe_one]
  exact mat3_diag_eq_scalar rfl

/-- `matM2 ^ 20 = matM2` in `SL(3, ZMod 7)`. -/
theorem matM2_pow_20 : matM2 ^ 20 = matM2 := by rw [pow_succ, matM2_pow_19, one_mul]

/-- Matrix entries of `matM2 ^ 20`. -/
theorem coe_matM2_pow_20 :
    ((matM2 ^ 20 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 2 (-1) 0 0 2 2 0 0 := by rw [matM2_pow_20, coe_matM2]

/-- `matM2` has order `19`. -/
theorem orderOf_matM2 : orderOf matM2 = 19 := by
  refine orderOf_eq_prime matM2_pow_19 fun h1 ↦ ?_
  have h01 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h1
  simp only [coe_matM2, mat3_01, SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact absurd h01 (by decide)

theorem matM2_pow_1_mem_classSet : matM2 ^ 1 ∈ classSet 0 2 := by
  rw [pow_one]; exact matM2_mem_classSet
theorem matM2_pow_2_mem_classSet : matM2 ^ 2 ∈ classSet 3 4 := mcs coe_matM2_pow_2
theorem matM2_pow_3_mem_classSet : matM2 ^ 3 ∈ classSet 3 4 := mcs coe_matM2_pow_3
theorem matM2_pow_4_mem_classSet : matM2 ^ 4 ∈ classSet 1 3 := mcs coe_matM2_pow_4
theorem matM2_pow_5_mem_classSet : matM2 ^ 5 ∈ classSet 4 3 := mcs coe_matM2_pow_5
theorem matM2_pow_6_mem_classSet : matM2 ^ 6 ∈ classSet 1 3 := mcs coe_matM2_pow_6
theorem matM2_pow_7_mem_classSet : matM2 ^ 7 ∈ classSet 0 2 := mcs coe_matM2_pow_7
theorem matM2_pow_8_mem_classSet : matM2 ^ 8 ∈ classSet 2 0 := mcs coe_matM2_pow_8
theorem matM2_pow_9_mem_classSet : matM2 ^ 9 ∈ classSet 1 3 := mcs coe_matM2_pow_9
theorem matM2_pow_10_mem_classSet : matM2 ^ 10 ∈ classSet 3 1 := mcs coe_matM2_pow_10
theorem matM2_pow_11_mem_classSet : matM2 ^ 11 ∈ classSet 0 2 := mcs coe_matM2_pow_11
theorem matM2_pow_12_mem_classSet : matM2 ^ 12 ∈ classSet 2 0 := mcs coe_matM2_pow_12
theorem matM2_pow_13_mem_classSet : matM2 ^ 13 ∈ classSet 3 1 := mcs coe_matM2_pow_13
theorem matM2_pow_14_mem_classSet : matM2 ^ 14 ∈ classSet 3 4 := mcs coe_matM2_pow_14
theorem matM2_pow_15_mem_classSet : matM2 ^ 15 ∈ classSet 3 1 := mcs coe_matM2_pow_15
theorem matM2_pow_16_mem_classSet : matM2 ^ 16 ∈ classSet 4 3 := mcs coe_matM2_pow_16
theorem matM2_pow_17_mem_classSet : matM2 ^ 17 ∈ classSet 4 3 := mcs coe_matM2_pow_17
theorem matM2_pow_18_mem_classSet : matM2 ^ 18 ∈ classSet 2 0 := mcs coe_matM2_pow_18
/-- The identity matrix lies in `[3, 3]`. -/
theorem one_mem_classSet_3_3 : (1 : SL(3, ZMod 7)) ∈ classSet 3 3 := by
  rw [mem_classSet_iff_trace_secondCharCoeff, SpecialLinearGroup.coe_one, Matrix.trace_one,
    Fintype.card_fin, secondCharCoeff_one]
  decide
theorem matM2_pow_19_mem_classSet : matM2 ^ 19 ∈ classSet 3 3 := by
  rw [matM2_pow_19]; exact one_mem_classSet_3_3
theorem matM2_pow_20_mem_classSet : matM2 ^ 20 ∈ classSet 0 2 := by
  rw [matM2_pow_20]; exact matM2_mem_classSet

/-! ### Explicit `19`-th powers and orders of representatives -/

private lemma orderOf_eq_57_of_pow_19_scalarFour {M : SL(3, ZMod 7)}
    (h19 : M ^ 19 = scalarFour) (hne : M ≠ scalarFour) : orderOf M = 57 := by
  have hB19 : (scalarTwo * M) ^ 19 = 1 := by
    rw [scalarTwo_mul_pow, scalarTwo_pow_nineteen, h19, scalarTwo_mul_scalarFour]
  have hBne : scalarTwo * M ≠ 1 := fun h1 ↦ hne (by
    have hmul := congrArg (scalarFour * ·) h1
    simpa [← mul_assoc] using hmul)
  have hM : M = scalarFour * (scalarTwo * M) := by simp [← mul_assoc]
  rw [hM]
  exact orderOf_scalarFour_mul_eq_57 (orderOf_eq_prime hB19 hBne)

private lemma orderOf_eq_57_of_pow_19_scalarTwo {M : SL(3, ZMod 7)}
    (h19 : M ^ 19 = scalarTwo) (hne : M ≠ scalarTwo) : orderOf M = 57 := by
  have hB19 : (scalarFour * M) ^ 19 = 1 := by
    rw [scalarFour_mul_pow, scalarFour_pow_nineteen, h19, scalarFour_mul_scalarTwo]
  have hBne : scalarFour * M ≠ 1 := fun h1 ↦ hne (by
    have hmul := congrArg (scalarTwo * ·) h1
    simpa [← mul_assoc] using hmul)
  have hM : M = scalarTwo * (scalarFour * M) := by simp [← mul_assoc]
  rw [hM]
  exact orderOf_scalarTwo_mul_eq_57 (orderOf_eq_prime hB19 hBne)

/-- `matM1 ^ 19 = scalarFour`. -/
theorem matM1_pow_19 : matM1 ^ 19 = scalarFour := by
  rw [matM1_eq_scalarFour_mul_matM2, scalarFour_mul_pow, scalarFour_pow_nineteen,
    matM2_pow_19, mul_one]

/-- `matM1` has order `57`. -/
theorem orderOf_matM1 : orderOf matM1 = 57 :=
  orderOf_matM1_eq_57_of_orderOf_matM2_eq_19 orderOf_matM2

/-- `matM3 ^ 19 = scalarTwo`. -/
theorem matM3_pow_19 : matM3 ^ 19 = scalarTwo := by
  rw [matM3_eq_scalarTwo_mul_matM2, scalarTwo_mul_pow, scalarTwo_pow_nineteen,
    matM2_pow_19, mul_one]

/-- `matM3` has order `57`. -/
theorem orderOf_matM3 : orderOf matM3 = 57 :=
  orderOf_matM3_eq_57_of_orderOf_matM2_eq_19 orderOf_matM2

/-- `mat10 ^ 19 = scalarFour`. -/
theorem mat10_pow_19 : mat10 ^ 19 = scalarFour := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, coe_mat10, coe_scalarFour]
  refine (mat3_pow_19_of_chain
    (A2 := mat3 0 1 (-1) 1 1 (-1) 0 (-1) 0) (A4 := mat3 1 2 (-1) 1 3 (-2) (-1) (-1) 1)
    (A8 := mat3 (-3) 2 1 (-1) (-1) (-2) (-3) 1 (-3))
    (A16 := mat3 (-3) 0 (-3) 3 (-3) 0 3 (-3) (-3)) (A18 := mat3 0 0 3 (-3) 0 0 (-3) 3 0)
    (A19 := mat3 (-3) 0 0 0 (-3) 0 0 0 (-3))).trans (mat3_diag_eq_scalar (by decide))

/-- `mat10` has order `57`. -/
theorem orderOf_mat10 : orderOf mat10 = 57 := by
  refine orderOf_eq_57_of_pow_19_scalarFour mat10_pow_19 fun h ↦ ?_
  have h01 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h
  simp only [coe_mat10, mat3_01, coe_scalarFour, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact absurd h01 (by decide)

/-- `mat13 ^ 19 = 1`. -/
theorem mat13_pow_19 : mat13 ^ 19 = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, coe_mat13, SpecialLinearGroup.coe_one]
  exact (mat3_pow_19_of_chain
    (A2 := mat3 (-3) 1 (-2) (-2) 1 (-2) 0 1 (-3)) (A4 := mat3 0 3 3 (-3) (-3) 1 (-2) (-2) 0)
    (A8 := mat3 (-1) (-1) 3 0 (-2) 2 (-1) 0 (-1))
    (A16 := mat3 (-2) 3 (-1) (-2) (-3) 1 2 1 (-2)) (A18 := mat3 0 0 1 (-2) 3 0 (-1) 1 0)
    (A19 := mat3 1 0 0 0 1 0 0 0 1)).trans (mat3_diag_eq_scalar rfl)

/-- `mat13` has order `19`. -/
theorem orderOf_mat13 : orderOf mat13 = 19 := by
  refine orderOf_eq_prime mat13_pow_19 fun h ↦ ?_
  have h01 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h
  simp only [coe_mat13, mat3_01, SpecialLinearGroup.coe_one,
    Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact absurd h01 (by decide)

/-- `mat15 ^ 19 = scalarTwo`. -/
theorem mat15_pow_19 : mat15 ^ 19 = scalarTwo := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, coe_mat15, coe_scalarTwo]
  refine (mat3_pow_19_of_chain
    (A2 := mat3 2 3 3 1 1 1 0 3 2) (A4 := mat3 0 (-3) 1 3 0 (-1) 3 2 0)
    (A8 := mat3 1 2 3 (-3) 3 3 (-1) (-2) 1)
    (A16 := mat3 (-1) 2 (-2) (-1) (-3) 3 (-3) (-3) (-1))
    (A18 := mat3 0 0 2 2 3 0 (-2) (-1) 0) (A19 := mat3 2 0 0 0 2 0 0 0 2)).trans
      (mat3_diag_eq_scalar rfl)

/-- `mat15` has order `57`. -/
theorem orderOf_mat15 : orderOf mat15 = 57 := by
  refine orderOf_eq_57_of_pow_19_scalarTwo mat15_pow_19 fun h ↦ ?_
  have h01 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h
  simp only [coe_mat15, mat3_01, coe_scalarTwo, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact absurd h01 (by decide)

/-- `mat62 ^ 19 = scalarTwo`. -/
theorem mat62_pow_19 : mat62 ^ 19 = scalarTwo := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_pow, coe_mat62, coe_scalarTwo]
  refine (mat3_pow_19_of_chain
    (A2 := mat3 (-2) (-3) (-3) 1 1 1 0 (-3) (-2)) (A4 := mat3 1 (-2) 2 (-1) 2 3 (-3) 3 1)
    (A8 := mat3 (-3) 0 (-2) 2 1 0 (-2) 1 (-3))
    (A16 := mat3 (-1) (-2) (-2) 3 1 3 0 (-2) (-1))
    (A18 := mat3 0 0 (-2) 2 (-3) 0 (-2) 1 0) (A19 := mat3 2 0 0 0 2 0 0 0 2)).trans
      (mat3_diag_eq_scalar rfl)

/-- `mat62` has order `57`. -/
theorem orderOf_mat62 : orderOf mat62 = 57 := by
  refine orderOf_eq_57_of_pow_19_scalarTwo mat62_pow_19 fun h ↦ ?_
  have h01 := congrArg (fun M : SL(3, ZMod 7) ↦ M.1 0 1) h
  simp only [coe_mat62, mat3_01, coe_scalarTwo, Matrix.scalar_apply,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1)] at h01
  exact absurd h01 (by decide)

/-! ### Uniformity of `[i, j]` sizes across the 18 valid pairs -/

private lemma ncard_classSet_eq_of_pow_0_2 {k : ℕ} {a b : ZMod 7}
    (hk2 : 2 ≤ k) (hk18 : k ≤ 18) (hmem : matM2 ^ k ∈ classSet a b) :
    (classSet a b).ncard = (classSet 0 2).ncard := by
  have h02_valid : ((0 : ZMod 7), (2 : ZMod 7)) ∈ validPairs := by rw [validPairs_def]; decide
  have h02_19 : ∀ M ∈ classSet 0 2, HasNoEigenvalue M ∧ orderOf M = 19 := fun M hM ↦
    ⟨hasNoEigenvalue_of_mem_classSet h02_valid hM, orderOf_eq_19_of_mem_classSet_0_2 hM⟩
  obtain ⟨v, w, heq, _, hcard⟩ :=
    pow_image_classSet_order19 h02_valid ⟨matM2, matM2_mem_classSet⟩ h02_19 hk2 hk18
  have hmk : matM2 ^ k ∈ classSet v w := by
    rw [← heq]
    exact ⟨matM2, matM2_mem_classSet, rfl⟩
  have heqv : (v, w) = (a, b) := by
    by_contra hne
    exact Set.disjoint_left.mp (classSet_disjoint hne) hmk hmem
  cases heqv
  exact hcard

private lemma ncard_scaleTwo (a b c d : ZMod 7) (ha : a = 2 * c) (hb : b = 4 * d)
    (h : (classSet c d).ncard = (classSet 0 2).ncard) :
    (classSet a b).ncard = (classSet 0 2).ncard := by
  subst ha hb
  exact (ncard_classSet_scaleTwo c d).trans h

private lemma ncard_classSet_eq_0_2_of_mem_validPairs {p : ZMod 7 × ZMod 7}
    (hp : p ∈ validPairs) :
    (classSet p.1 p.2).ncard = (classSet 0 2).ncard := by
  have h34 := ncard_classSet_eq_of_pow_0_2 (by decide) (by decide) matM2_pow_2_mem_classSet
  have h13 := ncard_classSet_eq_of_pow_0_2 (by decide) (by decide) matM2_pow_4_mem_classSet
  have h43 := ncard_classSet_eq_of_pow_0_2 (by decide) (by decide) matM2_pow_5_mem_classSet
  have h20 := ncard_classSet_eq_of_pow_0_2 (by decide) (by decide) matM2_pow_8_mem_classSet
  have h31 := ncard_classSet_eq_of_pow_0_2 (by decide) (by decide) matM2_pow_10_mem_classSet
  have h01 := ncard_scaleTwo 0 1 0 2 (by decide) (by decide) rfl
  have h04 := ncard_scaleTwo 0 4 0 1 (by decide) (by decide) h01
  have h25 := ncard_scaleTwo 2 5 1 3 (by decide) (by decide) h13
  have h46 := ncard_scaleTwo 4 6 2 5 (by decide) (by decide) h25
  have h40 := ncard_scaleTwo 4 0 2 0 (by decide) (by decide) h20
  have h10 := ncard_scaleTwo 1 0 4 0 (by decide) (by decide) h40
  have h64 := ncard_scaleTwo 6 4 3 1 (by decide) (by decide) h31
  have h52 := ncard_scaleTwo 5 2 6 4 (by decide) (by decide) h64
  have h62 := ncard_scaleTwo 6 2 3 4 (by decide) (by decide) h34
  have h51 := ncard_scaleTwo 5 1 6 2 (by decide) (by decide) h62
  have h15 := ncard_scaleTwo 1 5 4 3 (by decide) (by decide) h43
  have h26 := ncard_scaleTwo 2 6 1 5 (by decide) (by decide) h15
  simp only [validPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | assumption

/-- All `18` characteristic-polynomial sets `classSet p.1 p.2` (`p ∈ validPairs`) have the same
cardinality. -/
theorem ncard_classSet_eq_of_mem_validPairs {p q : ZMod 7 × ZMod 7}
    (hp : p ∈ validPairs) (hq : q ∈ validPairs) :
    (classSet p.1 p.2).ncard = (classSet q.1 q.2).ncard :=
  (ncard_classSet_eq_0_2_of_mem_validPairs hp).trans
    (ncard_classSet_eq_0_2_of_mem_validPairs hq).symm

/-! ### Conjugacy class construction across the 18 pairs -/

/-- If `M` has order `19` and `K` is a conjugacy class of order-`19` elements in `SL(3, ZMod 7)`,
then some power `M ^ c` (`1 ≤ c ≤ 18`) lies in `K`. -/
theorem exists_pow_mem_conjClass_of_orderOf_19 {M : SL(3, ZMod 7)} (hM : orderOf M = 19)
    {K : ConjClasses SL(3, ZMod 7)} (hK : ∀ N ∈ K.carrier, orderOf N = 19) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 18 ∧ M ^ c ∈ K.carrier := by
  obtain ⟨N, hNK⟩ := K.exists_rep
  have hN19 : orderOf N = 19 := hK N (ConjClasses.mem_carrier_iff_mk_eq.mpr hNK)
  obtain ⟨P, hP⟩ := (mem_range_coe_sylow19_iff (Subgroup.zpowers M)).mpr
    (by rw [Nat.card_zpowers, hM])
  obtain ⟨Q, hQ⟩ := (mem_range_coe_sylow19_iff (Subgroup.zpowers N)).mpr
    (by rw [Nat.card_zpowers, hN19])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(3, ZMod 7) Q P
  have hgN_mem : g * N * g⁻¹ ∈ Subgroup.zpowers M := by
    rw [← hP, ← hg]
    exact ⟨N, hQ.symm ▸ Subgroup.mem_zpowers N, rfl⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hgN_mem
  set c : ℕ := (m % (19 : ℤ)).toNat
  have hc_nonneg : 0 ≤ m % (19 : ℤ) := Int.emod_nonneg m (by decide)
  have hc_lt : c < 19 := by
    have hlt := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 19)
    omega
  have hpow : M ^ c = g * N * g⁻¹ := by
    rw [← zpow_natCast, Int.toNat_of_nonneg hc_nonneg,
      show (m % (19 : ℤ)) = m % (orderOf M : ℤ) by rw [hM]; rfl, zpow_mod_orderOf, hm]
  have hc_ne0 : c ≠ 0 := by
    intro hc0
    rw [hc0, pow_zero] at hpow
    have hord1 : orderOf (g * N * g⁻¹) = 1 := by rw [← hpow, orderOf_one]
    have hordN : orderOf (g * N * g⁻¹) = 19 :=
      (orderOf_eq_of_isConj (isConj_iff.mpr ⟨g, rfl⟩).symm).trans hN19
    omega
  refine ⟨c, by omega, by omega, ?_⟩
  rw [hpow, ConjClasses.mem_carrier_iff_mk_eq, ← hNK, ConjClasses.mk_eq_mk_iff_isConj]
  exact (isConj_iff.mpr ⟨g, rfl⟩).symm

/-- Any conjugacy class in `SL(3, ZMod 7)` consisting of eigenvalue-less matrices is contained
in `classSet i j` for some `(i, j) ∈ validPairs`. -/
theorem conjClass_subset_classSet_of_hasNoEigenvalue {K : ConjClasses SL(3, ZMod 7)}
    (hK : ∀ X ∈ K.carrier, HasNoEigenvalue X) :
    ∃ i j : ZMod 7, (i, j) ∈ validPairs ∧ K.carrier ⊆ classSet i j := by
  obtain ⟨X, hXK⟩ := K.exists_rep
  obtain ⟨⟨i, j⟩, hij, hXij⟩ :=
    (hasNoEigenvalue_iff_exists_mem_validPairs X).mp
      (hK X (ConjClasses.mem_carrier_iff_mk_eq.mpr hXK))
  refine ⟨i, j, hij, fun Y hY ↦ ?_⟩
  have hconj : IsConj X Y := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, hXK, ConjClasses.mem_carrier_iff_mk_eq.mp hY]
  rw [mem_classSet_iff, ← charpoly_eq_of_isConj hconj]
  exact mem_classSet_iff.mp hXij

/-- Canonical representative in `SL(3, ZMod 7)` for each of the `18` valid pairs `(i, j)`. -/
def repOfPair (p : ZMod 7 × ZMod 7) : SL(3, ZMod 7) :=
  match p.1.val, p.2.val with
  | 0, 4 => matM1
  | 0, 2 => matM2
  | 0, 1 => matM3
  | 1, 3 => matM2 ^ 6
  | 2, 0 => matM2 ^ 8
  | 3, 1 => matM2 ^ 15
  | 3, 4 => matM2 ^ 2
  | 4, 3 => matM2 ^ 5
  | 2, 5 => scalarTwo * matM2 ^ 6
  | 4, 6 => scalarFour * matM2 ^ 6
  | 4, 0 => scalarTwo * matM2 ^ 8
  | 1, 0 => scalarFour * matM2 ^ 8
  | 6, 4 => scalarTwo * matM2 ^ 15
  | 5, 2 => scalarFour * matM2 ^ 15
  | 6, 2 => scalarTwo * matM2 ^ 2
  | 5, 1 => scalarFour * matM2 ^ 2
  | 1, 5 => scalarTwo * matM2 ^ 5
  | 2, 6 => scalarFour * matM2 ^ 5
  | _, _ => 1

/-- Definitional formula for `repOfPair`. -/
theorem repOfPair_def (p : ZMod 7 × ZMod 7) :
    repOfPair p =
      match p.1.val, p.2.val with
      | 0, 4 => matM1
      | 0, 2 => matM2
      | 0, 1 => matM3
      | 1, 3 => matM2 ^ 6
      | 2, 0 => matM2 ^ 8
      | 3, 1 => matM2 ^ 15
      | 3, 4 => matM2 ^ 2
      | 4, 3 => matM2 ^ 5
      | 2, 5 => scalarTwo * matM2 ^ 6
      | 4, 6 => scalarFour * matM2 ^ 6
      | 4, 0 => scalarTwo * matM2 ^ 8
      | 1, 0 => scalarFour * matM2 ^ 8
      | 6, 4 => scalarTwo * matM2 ^ 15
      | 5, 2 => scalarFour * matM2 ^ 15
      | 6, 2 => scalarTwo * matM2 ^ 2
      | 5, 1 => scalarFour * matM2 ^ 2
      | 1, 5 => scalarTwo * matM2 ^ 5
      | 2, 6 => scalarFour * matM2 ^ 5
      | _, _ => 1 := by rfl

/-- Each canonical representative `repOfPair p` (`p ∈ validPairs`) belongs to
`classSet p.1 p.2`. -/
theorem repOfPair_mem_classSet {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    repOfPair p ∈ classSet p.1 p.2 := by
  simp only [validPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact matM3_mem_classSet
  · exact matM2_mem_classSet
  · exact matM1_mem_classSet
  · exact (scalarFour_mul_mem_classSet_iff (i := 2) (j := 0)).mpr matM2_pow_8_mem_classSet
  · exact matM2_pow_6_mem_classSet
  · exact (scalarTwo_mul_mem_classSet_iff (i := 4) (j := 3)).mpr matM2_pow_5_mem_classSet
  · exact matM2_pow_8_mem_classSet
  · exact (scalarTwo_mul_mem_classSet_iff (i := 1) (j := 3)).mpr matM2_pow_6_mem_classSet
  · exact (scalarFour_mul_mem_classSet_iff (i := 4) (j := 3)).mpr matM2_pow_5_mem_classSet
  · exact matM2_pow_15_mem_classSet
  · exact matM2_pow_2_mem_classSet
  · exact (scalarTwo_mul_mem_classSet_iff (i := 2) (j := 0)).mpr matM2_pow_8_mem_classSet
  · exact matM2_pow_5_mem_classSet
  · exact (scalarFour_mul_mem_classSet_iff (i := 1) (j := 3)).mpr matM2_pow_6_mem_classSet
  · exact (scalarFour_mul_mem_classSet_iff (i := 3) (j := 4)).mpr matM2_pow_2_mem_classSet
  · exact (scalarFour_mul_mem_classSet_iff (i := 3) (j := 1)).mpr matM2_pow_15_mem_classSet
  · exact (scalarTwo_mul_mem_classSet_iff (i := 3) (j := 4)).mpr matM2_pow_2_mem_classSet
  · exact (scalarTwo_mul_mem_classSet_iff (i := 3) (j := 1)).mpr matM2_pow_15_mem_classSet

/-- For every `p ∈ validPairs`, the conjugacy class of `repOfPair p` lies inside
`classSet p.1 p.2` and has cardinality `2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_conjClass_repOfPair {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    (ConjClasses.mk (repOfPair p)).carrier ⊆ classSet p.1 p.2 ∧
      (ConjClasses.mk (repOfPair p)).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  have hsub : (ConjClasses.mk (repOfPair p)).carrier ⊆ classSet p.1 p.2 := by
    intro M hM
    have hconj : IsConj M (repOfPair p) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hM)
    rw [mem_classSet_iff, charpoly_eq_of_isConj hconj]
    exact mem_classSet_iff.mp (repOfPair_mem_classSet hp)
  refine ⟨hsub, ?_⟩
  have hpow : ∀ k : ℕ, Nat.Coprime k 19 →
      (ConjClasses.mk (matM2 ^ k)).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := fun k hk ↦
    (conjClass_pow_same_size matM2 (by decide) orderOf_matM2 hk).2.trans ncard_conjClass_matM2
  simp only [validPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ncard_conjClass_matM3
  · exact ncard_conjClass_matM2
  · exact ncard_conjClass_matM1
  · exact (ncard_conjClass_scaleFour _).trans (hpow 8 (by decide))
  · exact hpow 6 (by decide)
  · exact (ncard_conjClass_scaleTwo _).trans (hpow 5 (by decide))
  · exact hpow 8 (by decide)
  · exact (ncard_conjClass_scaleTwo _).trans (hpow 6 (by decide))
  · exact (ncard_conjClass_scaleFour _).trans (hpow 5 (by decide))
  · exact hpow 15 (by decide)
  · exact hpow 2 (by decide)
  · exact (ncard_conjClass_scaleTwo _).trans (hpow 8 (by decide))
  · exact hpow 5 (by decide)
  · exact (ncard_conjClass_scaleFour _).trans (hpow 6 (by decide))
  · exact (ncard_conjClass_scaleFour _).trans (hpow 2 (by decide))
  · exact (ncard_conjClass_scaleFour _).trans (hpow 15 (by decide))
  · exact (ncard_conjClass_scaleTwo _).trans (hpow 2 (by decide))
  · exact (ncard_conjClass_scaleTwo _).trans (hpow 15 (by decide))

private lemma distinctConjClasses_on_subset (S : Finset (ZMod 7 × ZMod 7))
    (hS : ∀ p ∈ S, p ∈ validPairs) :
    ∃ K : ZMod 7 × ZMod 7 → ConjClasses SL(3, ZMod 7),
      Set.InjOn K (S : Set (ZMod 7 × ZMod 7)) ∧
      ∀ p ∈ S, (K p).carrier ⊆ classSet p.1 p.2 ∧
        (K p).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  refine ⟨fun p ↦ ConjClasses.mk (repOfPair p), fun p hp q hq heq ↦ ?_,
    fun p hp ↦ ncard_conjClass_repOfPair (hS p hp)⟩
  dsimp only at heq
  by_contra hne
  have hmem : repOfPair p ∈ (ConjClasses.mk (repOfPair q)).carrier := by
    rw [← heq]
    exact ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
  exact Set.disjoint_left.mp (classSet_disjoint hne) (repOfPair_mem_classSet (hS p hp))
    ((ncard_conjClass_repOfPair (hS q hq)).1 hmem)

/-- Distinct conjugacy classes of size `2 ^ 5 * 3 ^ 2 * 7 ^ 3` inside `[0, 1]`, `[0, 2]`, and
`[0, 4]`. -/
theorem distinctConjClasses_threePairs :
    ∃ K : ZMod 7 × ZMod 7 → ConjClasses SL(3, ZMod 7),
      Set.InjOn K ({(0, 1), (0, 2), (0, 4)} : Set (ZMod 7 × ZMod 7)) ∧
      ∀ p ∈ ({(0, 1), (0, 2), (0, 4)} : Finset (ZMod 7 × ZMod 7)),
        (K p).carrier ⊆ classSet p.1 p.2 ∧
        (K p).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    distinctConjClasses_on_subset {(0, 1), (0, 2), (0, 4)} (by rw [validPairs_def]; decide)

/-- Distinct conjugacy classes of size `2 ^ 5 * 3 ^ 2 * 7 ^ 3` inside `[1, 3]`, `[2, 0]`,
`[3, 1]`, `[3, 4]`, and `[4, 3]`. -/
theorem distinctConjClasses_fivePairs :
    ∃ K : ZMod 7 × ZMod 7 → ConjClasses SL(3, ZMod 7),
      Set.InjOn K ({(1, 3), (2, 0), (3, 1), (3, 4), (4, 3)} : Set (ZMod 7 × ZMod 7)) ∧
      ∀ p ∈ ({(1, 3), (2, 0), (3, 1), (3, 4), (4, 3)} : Finset (ZMod 7 × ZMod 7)),
        (K p).carrier ⊆ classSet p.1 p.2 ∧
        (K p).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    distinctConjClasses_on_subset {(1, 3), (2, 0), (3, 1), (3, 4), (4, 3)}
      (by rw [validPairs_def]; decide)

/-- Distinct conjugacy classes of size `2 ^ 5 * 3 ^ 2 * 7 ^ 3` inside the remaining `10` pairs. -/
theorem distinctConjClasses_tenPairs :
    ∃ K : ZMod 7 × ZMod 7 → ConjClasses SL(3, ZMod 7),
      Set.InjOn K ({(2, 5), (4, 6), (4, 0), (1, 0), (6, 4),
        (5, 2), (6, 2), (5, 1), (1, 5), (2, 6)} : Set (ZMod 7 × ZMod 7)) ∧
      ∀ p ∈ ({(2, 5), (4, 6), (4, 0), (1, 0), (6, 4),
        (5, 2), (6, 2), (5, 1), (1, 5), (2, 6)} : Finset (ZMod 7 × ZMod 7)),
        (K p).carrier ⊆ classSet p.1 p.2 ∧
        (K p).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    distinctConjClasses_on_subset {(2, 5), (4, 6), (4, 0), (1, 0), (6, 4),
      (5, 2), (6, 2), (5, 1), (1, 5), (2, 6)} (by rw [validPairs_def]; decide)

/-- There exist `18` distinct conjugacy classes of size `2 ^ 5 * 3 ^ 2 * 7 ^ 3` in
`SL(3, ZMod 7)`, one contained in each `classSet p.1 p.2` for `p ∈ validPairs`. -/
theorem distinctConjClasses_eighteenPairs :
    ∃ K : ZMod 7 × ZMod 7 → ConjClasses SL(3, ZMod 7),
      Set.InjOn K (validPairs : Set (ZMod 7 × ZMod 7)) ∧
      ∀ p ∈ validPairs,
        (K p).carrier ⊆ classSet p.1 p.2 ∧
        (K p).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 :=
  distinctConjClasses_on_subset validPairs fun _ h ↦ h

/-! ### Characterization of orders `19` and `57` -/

private lemma valid_of_mem_order19Pairs {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs) :
    p ∈ validPairs := by
  rw [← order19Pairs_union_order57Pairs]
  exact Finset.mem_union_left _ hp

private lemma valid_of_mem_order57Pairs {p : ZMod 7 × ZMod 7} (hp : p ∈ order57Pairs) :
    p ∈ validPairs := by
  rw [← order19Pairs_union_order57Pairs]
  exact Finset.mem_union_right _ hp

/-- Every matrix in `classSet p.1 p.2` for `p ∈ order19Pairs` has order `19`. -/
theorem orderOf_eq_19_on_order19Pairs {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) : orderOf M = 19 := by
  have hpv := valid_of_mem_order19Pairs hp
  have hno : ∀ X ∈ classSet p.1 p.2, HasNoEigenvalue X := fun X hX ↦
    hasNoEigenvalue_of_mem_classSet hpv hX
  rw [orderOf_eq_of_mem_same_classSet hno hM (repOfPair_mem_classSet hpv)]
  have hpow19 : ∀ k : ℕ, Nat.Coprime k 19 → orderOf (matM2 ^ k) = 19 := fun k hk ↦
    orderOf_pow_eq_of_coprime orderOf_matM2 hk
  simp only [order19Pairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact orderOf_matM2
  · exact hpow19 6 (by decide)
  · exact hpow19 8 (by decide)
  · exact hpow19 15 (by decide)
  · exact hpow19 2 (by decide)
  · exact hpow19 5 (by decide)

/-- Every matrix in `classSet p.1 p.2` for `p ∈ order57Pairs` has order `57`. -/
theorem orderOf_eq_57_on_order57Pairs {p : ZMod 7 × ZMod 7} (hp : p ∈ order57Pairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) : orderOf M = 57 := by
  have hpv := valid_of_mem_order57Pairs hp
  have hno : ∀ X ∈ classSet p.1 p.2, HasNoEigenvalue X := fun X hX ↦
    hasNoEigenvalue_of_mem_classSet hpv hX
  rw [orderOf_eq_of_mem_same_classSet hno hM (repOfPair_mem_classSet hpv)]
  have hpow19 : ∀ k : ℕ, Nat.Coprime k 19 → orderOf (matM2 ^ k) = 19 := fun k hk ↦
    orderOf_pow_eq_of_coprime orderOf_matM2 hk
  simp only [order57Pairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orderOf_matM3
  · exact orderOf_matM1
  · exact orderOf_scalarFour_mul_eq_57 (hpow19 8 (by decide))
  · exact orderOf_scalarTwo_mul_eq_57 (hpow19 5 (by decide))
  · exact orderOf_scalarTwo_mul_eq_57 (hpow19 6 (by decide))
  · exact orderOf_scalarFour_mul_eq_57 (hpow19 5 (by decide))
  · exact orderOf_scalarTwo_mul_eq_57 (hpow19 8 (by decide))
  · exact orderOf_scalarFour_mul_eq_57 (hpow19 6 (by decide))
  · exact orderOf_scalarFour_mul_eq_57 (hpow19 2 (by decide))
  · exact orderOf_scalarFour_mul_eq_57 (hpow19 15 (by decide))
  · exact orderOf_scalarTwo_mul_eq_57 (hpow19 2 (by decide))
  · exact orderOf_scalarTwo_mul_eq_57 (hpow19 15 (by decide))

/-- Partition of the `18` valid pairs into order-`19` and order-`57` classes. -/
theorem orderOf_eq_19_or_57_on_validPairs :
    (∀ p ∈ order19Pairs, ∀ M ∈ classSet p.1 p.2, orderOf M = 19) ∧
      (∀ p ∈ order57Pairs, ∀ M ∈ classSet p.1 p.2, orderOf M = 57) :=
  ⟨fun _ hp _ hM ↦ orderOf_eq_19_on_order19Pairs hp hM,
   fun _ hp _ hM ↦ orderOf_eq_57_on_order57Pairs hp hM⟩

/-- Every eigenvalue-less matrix in `SL(3, ZMod 7)` has order `19` or `57`. -/
theorem orderOf_eq_19_or_57_of_noEigen {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M) :
    orderOf M = 19 ∨ orderOf M = 57 := by
  obtain ⟨p, hp, hMp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp hM
  rw [← order19Pairs_union_order57Pairs, Finset.mem_union] at hp
  rcases hp with hp19 | hp57
  · exact Or.inl (orderOf_eq_19_on_order19Pairs hp19 hMp)
  · exact Or.inr (orderOf_eq_57_on_order57Pairs hp57 hMp)

/-- Every element of order `19` in `SL(3, ZMod 7)` has no eigenvalues in `ZMod 7`. -/
theorem hasNoEigenvalue_of_orderOf_eq_19 {M : SL(3, ZMod 7)} (hM : orderOf M = 19) :
    HasNoEigenvalue M := by
  have hK19 : ∀ N ∈ (ConjClasses.mk M).carrier, orderOf N = 19 := fun N hN ↦ by
    have hconj : IsConj N M :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hN)
    exact (orderOf_eq_of_isConj hconj).trans hM
  obtain ⟨c, hc1, hc18, hmc⟩ := exists_pow_mem_conjClass_of_orderOf_19 orderOf_matM2 hK19
  have hno_c : HasNoEigenvalue (matM2 ^ c) :=
    hasNoEigenvalue_pow_of_prime matM2_hasNoEigenvalue orderOf_matM2 Fact.out hc1 hc18
  have hconj : IsConj (matM2 ^ c) M :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hmc)
  exact (hasNoEigenvalue_iff_of_isConj hconj).mp hno_c

/-- Every element of order `57` in `SL(3, ZMod 7)` has no eigenvalues in `ZMod 7`. -/
theorem hasNoEigenvalue_of_orderOf_eq_57 {M : SL(3, ZMod 7)} (hM : orderOf M = 57) :
    HasNoEigenvalue M := by
  have hord3 : orderOf (M ^ 3) = 19 := by
    rw [orderOf_pow' M (by decide : 3 ≠ 0), hM]; decide
  have hno3 : HasNoEigenvalue (M ^ 3) := hasNoEigenvalue_of_orderOf_eq_19 hord3
  rw [hasNoEigenvalue_iff_no_eigenvector] at hno3 ⊢
  intro μ v hv0 hMv
  apply hno3 (μ ^ 3) v hv0
  have hpow (k : ℕ) : (M ^ k).1 *ᵥ v = (μ ^ k) • v := by
    rw [SpecialLinearGroup.coe_pow]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hMv, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
  exact hpow 3

/-- A matrix `M ∈ SL(3, ZMod 7)` has order `19` or `57` iff it has no eigenvalues in `ZMod 7`. -/
theorem orderOf_eq_19_or_57_iff_hasNoEigenvalue (M : SL(3, ZMod 7)) :
    orderOf M = 19 ∨ orderOf M = 57 ↔ HasNoEigenvalue M :=
  ⟨fun h ↦ h.elim hasNoEigenvalue_of_orderOf_eq_19 hasNoEigenvalue_of_orderOf_eq_57,
   orderOf_eq_19_or_57_of_noEigen⟩

/-! ### Sylow `19`-subgroups, exact class sizes, and total counts -/

private lemma ncard_biUnion_classSet (S : Finset (ZMod 7 × ZMod 7)) :
    (⋃ p ∈ S, classSet p.1 p.2).ncard = ∑ p ∈ S, (classSet p.1 p.2).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq]
    · rw [ih]
    · rw [Set.disjoint_left]
      intro M hMa hMs
      simp only [Set.mem_iUnion, exists_prop] at hMs
      rcases hMs with ⟨b, hb, hMb⟩
      exact Set.disjoint_left.mp
        (classSet_disjoint (fun h ↦ ha (by cases a; cases b; cases h; exact hb))) hMa hMb

private lemma order19Set_eq_biUnion :
    { M : SL(3, ZMod 7) | orderOf M = 19 } = ⋃ p ∈ order19Pairs, classSet p.1 p.2 := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro h19
    obtain ⟨p, hp, hMp⟩ :=
      (hasNoEigenvalue_iff_exists_mem_validPairs M).mp (hasNoEigenvalue_of_orderOf_eq_19 h19)
    rw [← order19Pairs_union_order57Pairs, Finset.mem_union] at hp
    rcases hp with hp19 | hp57
    · exact ⟨p, hp19, hMp⟩
    · have h57 := orderOf_eq_57_on_order57Pairs hp57 hMp
      omega
  · rintro ⟨p, hp, hMp⟩
    exact orderOf_eq_19_on_order19Pairs hp hMp

/-- The number of elements of order `19` in `SL(3, ZMod 7)` equals
`18 * Nat.card (Sylow 19 SL(3, ZMod 7))`. -/
theorem ncard_order19_eq_18_mul_sylow19 :
    { M : SL(3, ZMod 7) | orderOf M = 19 }.ncard =
      18 * Nat.card (Sylow 19 SL(3, ZMod 7)) := by
  classical
  let A := { M : SL(3, ZMod 7) | orderOf M = 19 }
  let S (P : Sylow 19 SL(3, ZMod 7)) : Set SL(3, ZMod 7) :=
    { M | M ∈ (P : Subgroup SL(3, ZMod 7)) ∧ M ≠ 1 }
  let f : (Σ P : Sylow 19 SL(3, ZMod 7), S P) → A := fun x ↦
    ⟨x.2.1, by
      let H : Subgroup SL(3, ZMod 7) := x.1
      let y : H := ⟨x.2.1, x.2.2.1⟩
      have hdvd : orderOf y ∣ Nat.card H := orderOf_dvd_natCard y
      have hcard : Nat.card H = 19 := natCard_sylow19 x.1
      rw [← Subgroup.orderOf_coe y, hcard] at hdvd
      rcases (Nat.dvd_prime (Fact.out : Nat.Prime 19)).mp hdvd with h1 | h19
      · exact absurd (orderOf_eq_one_iff.mp h1) x.2.2.2
      · exact h19⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨P, ⟨M, hMP, hM1⟩⟩ ⟨Q, ⟨N, hNQ, hN1⟩⟩ hEq
      have hMN : M = N := congrArg Subtype.val hEq
      subst hMN
      have hPQ : P = Q := by
        by_contra hne
        have hcoe_ne : (P : Subgroup SL(3, ZMod 7)) ≠ (Q : Subgroup SL(3, ZMod 7)) :=
          fun h ↦ hne (Sylow.ext h)
        have hbot :=
          inf_eq_bot_of_ne_of_natCard_eq_19 hcoe_ne (natCard_sylow19 P) (natCard_sylow19 Q)
        have hmem : M ∈ (P : Subgroup SL(3, ZMod 7)) ⊓ (Q : Subgroup SL(3, ZMod 7)) := ⟨hMP, hNQ⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hM1 hmem
      subst hPQ
      rfl
    · rintro ⟨M, hM19⟩
      have hM19' : orderOf M = 19 := hM19
      obtain ⟨P, hP⟩ := (mem_range_coe_sylow19_iff (Subgroup.zpowers M)).mpr
        (by rw [Nat.card_zpowers, hM19'])
      have hM1 : M ≠ 1 := fun h ↦ by
        rw [h, orderOf_one] at hM19'
        exact absurd hM19' (by decide)
      exact ⟨⟨P, ⟨M, hP.symm ▸ Subgroup.mem_zpowers M, hM1⟩⟩, rfl⟩
  have hfiber_card : ∀ P : Sylow 19 SL(3, ZMod 7), (S P).ncard = 18 := fun P ↦ by
    let H : Subgroup SL(3, ZMod 7) := P
    have heq : S P = (H : Set SL(3, ZMod 7)) \ {(1 : SL(3, ZMod 7))} := by
      ext M
      simp only [S, Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff]
      rfl
    have hcardH : (H : Set SL(3, ZMod 7)).ncard = 19 := by
      rw [← Nat.card_coe_set_eq]
      exact natCard_sylow19 P
    rw [heq, Set.ncard_sdiff (Set.singleton_subset_iff.mpr H.one_mem) (Set.toFinite _),
      hcardH, Set.ncard_singleton]
  rw [← Nat.card_coe_set_eq A, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hsum (P : Sylow 19 SL(3, ZMod 7)) : Fintype.card (S P) = 18 :=
    (Nat.card_eq_fintype_card (α := S P)).symm.trans
      ((Nat.card_coe_set_eq (S P)).trans (hfiber_card P))
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
    ← Nat.card_eq_fintype_card]

/-- The number of elements of order `19` or `57` in `SL(3, ZMod 7)` equals
`54 * Nat.card (Sylow 19 SL(3, ZMod 7))`. -/
theorem ncard_order19_or_57_eq_54_mul_sylow19 :
    { M : SL(3, ZMod 7) | orderOf M = 19 ∨ orderOf M = 57 }.ncard =
      54 * Nat.card (Sylow 19 SL(3, ZMod 7)) := by
  have hset_eq : { M : SL(3, ZMod 7) | orderOf M = 19 ∨ orderOf M = 57 } = noEigenSet := by
    ext M
    simp only [Set.mem_ofPred_eq, mem_noEigenSet_iff, orderOf_eq_19_or_57_iff_hasNoEigenvalue]
  have h19 : { M : SL(3, ZMod 7) | orderOf M = 19 }.ncard = 6 * (classSet 0 2).ncard := by
    rw [order19Set_eq_biUnion, ncard_biUnion_classSet]
    have hconst : ∀ p ∈ order19Pairs, (classSet p.1 p.2).ncard = (classSet 0 2).ncard :=
      fun p hp ↦ ncard_classSet_eq_0_2_of_mem_validPairs (valid_of_mem_order19Pairs hp)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_order19Pairs, smul_eq_mul]
  have hall : noEigenSet.ncard = 18 * (classSet 0 2).ncard := by
    rw [noEigenSet_eq_biUnion_validPairs, ncard_biUnion_classSet]
    have hconst : ∀ p ∈ validPairs, (classSet p.1 p.2).ncard = (classSet 0 2).ncard :=
      fun p hp ↦ ncard_classSet_eq_0_2_of_mem_validPairs hp
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_validPairs, smul_eq_mul]
  rw [hset_eq, hall, show 18 * (classSet 0 2).ncard = 3 * (6 * (classSet 0 2).ncard) by ring,
    ← h19, ncard_order19_eq_18_mul_sylow19]
  ring

/-- `SL(3, ZMod 7)` has exactly `2 ^ 5 * 3 * 7 ^ 3` Sylow `19`-subgroups. -/
theorem natCard_sylow19_eq : Nat.card (Sylow 19 SL(3, ZMod 7)) = 2 ^ 5 * 3 * 7 ^ 3 := by
  have hle_pair : ∀ p ∈ validPairs, 2 ^ 5 * 3 ^ 2 * 7 ^ 3 ≤ (classSet p.1 p.2).ncard :=
    fun p hp ↦ by
      have ⟨hsub, hcard⟩ := ncard_conjClass_repOfPair hp
      rw [← hcard]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hno_ge : 2 ^ 6 * 3 ^ 4 * 7 ^ 3 ≤ noEigenSet.ncard := by
    rw [noEigenSet_eq_biUnion_validPairs, ncard_biUnion_classSet]
    calc
      2 ^ 6 * 3 ^ 4 * 7 ^ 3 = ∑ _p ∈ validPairs, (2 ^ 5 * 3 ^ 2 * 7 ^ 3) := by
        rw [Finset.sum_const, card_validPairs, smul_eq_mul]
        norm_num
      _ ≤ ∑ p ∈ validPairs, (classSet p.1 p.2).ncard := Finset.sum_le_sum hle_pair
  have hno_eq : noEigenSet.ncard = 54 * Nat.card (Sylow 19 SL(3, ZMod 7)) := by
    have hset_eq : noEigenSet = { M : SL(3, ZMod 7) | orderOf M = 19 ∨ orderOf M = 57 } := by
      ext M
      simp only [mem_noEigenSet_iff, Set.mem_ofPred_eq, orderOf_eq_19_or_57_iff_hasNoEigenvalue]
    rw [hset_eq, ncard_order19_or_57_eq_54_mul_sylow19]
  have hge : 2 ^ 5 * 3 * 7 ^ 3 ≤ Nat.card (Sylow 19 SL(3, ZMod 7)) := by omega
  obtain ⟨_, _, hmod, hdvd, _⟩ := sylow19_summary_SL3
  have hmod' : Nat.card (Sylow 19 SL(3, ZMod 7)) % 19 = 1 := by
    simpa [Nat.ModEq] using hmod
  rcases dvd_sylow19_candidates hmod' hdvd with h1 | h2 | h3 | h4 | h5 | h6
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h6

/-- There are `2 ^ 6 * 3 ^ 4 * 7 ^ 3` eigenvalue-less matrices in `SL(3, ZMod 7)`. -/
theorem ncard_noEigenSet_eq : noEigenSet.ncard = 2 ^ 6 * 3 ^ 4 * 7 ^ 3 := by
  have hset_eq : noEigenSet = { M : SL(3, ZMod 7) | orderOf M = 19 ∨ orderOf M = 57 } := by
    ext M
    simp only [mem_noEigenSet_iff, Set.mem_ofPred_eq, orderOf_eq_19_or_57_iff_hasNoEigenvalue]
  rw [hset_eq, ncard_order19_or_57_eq_54_mul_sylow19, natCard_sylow19_eq]
  norm_num

/-- Each of the `18` sets `classSet p.1 p.2` (`p ∈ validPairs`) has size
`2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_classSet_eq_of_mem_validPairs_val {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    (classSet p.1 p.2).ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  have hall : noEigenSet.ncard = 18 * (classSet 0 2).ncard := by
    rw [noEigenSet_eq_biUnion_validPairs, ncard_biUnion_classSet]
    have hconst : ∀ q ∈ validPairs, (classSet q.1 q.2).ncard = (classSet 0 2).ncard :=
      fun q hq ↦ ncard_classSet_eq_0_2_of_mem_validPairs hq
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_validPairs, smul_eq_mul]
  rw [ncard_noEigenSet_eq] at hall
  rw [ncard_classSet_eq_0_2_of_mem_validPairs hp]
  omega

/-- Each of the `18` sets `classSet p.1 p.2` (`p ∈ validPairs`) is itself the conjugacy class
of `repOfPair p`. -/
theorem classSet_eq_conjClass_carrier_of_mem_validPairs {p : ZMod 7 × ZMod 7}
    (hp : p ∈ validPairs) :
    classSet p.1 p.2 = (ConjClasses.mk (repOfPair p)).carrier := by
  obtain ⟨hsub, hcard⟩ := ncard_conjClass_repOfPair hp
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard, ncard_classSet_eq_of_mem_validPairs_val hp]) (Set.toFinite _)).symm

/-- Every eigenvalue-less matrix `M ∈ SL(3, ZMod 7)` has conjugacy class size
`2 ^ 5 * 3 ^ 2 * 7 ^ 3` and centralizer size `57`. -/
theorem ncard_conjClass_and_centralizer_of_hasNoEigenvalue {M : SL(3, ZMod 7)}
    (hM : HasNoEigenvalue M) :
    (ConjClasses.mk M).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 ∧
      Nat.card (Subgroup.centralizer ({M} : Set SL(3, ZMod 7))) = 57 := by
  obtain ⟨p, hp, hMp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp hM
  rw [classSet_eq_conjClass_carrier_of_mem_validPairs hp,
    ConjClasses.mem_carrier_iff_mk_eq] at hMp
  have hconj_card : (ConjClasses.mk M).carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
    rw [hMp]
    exact (ncard_conjClass_repOfPair hp).2
  refine ⟨hconj_card, ?_⟩
  have hmul := ncard_conjClass_mul_natCard_centralizer M
  rw [hconj_card, natCard_SL3F7] at hmul
  omega

/-- There are exactly `18` conjugacy classes in `SL(3, ZMod 7)` consisting of eigenvalue-less
matrices. -/
theorem ncard_noEigen_conjClasses_eq :
    ({ K : ConjClasses SL(3, ZMod 7) | ∀ M ∈ K.carrier, HasNoEigenvalue M }).ncard = 18 := by
  have heq : { K : ConjClasses SL(3, ZMod 7) | ∀ M ∈ K.carrier, HasNoEigenvalue M } =
      (fun p : ZMod 7 × ZMod 7 ↦ ConjClasses.mk (repOfPair p)) ''
        (validPairs : Set (ZMod 7 × ZMod 7)) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hK
      obtain ⟨M, hMK⟩ := K.exists_rep
      have hM_mem : M ∈ K.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr hMK
      obtain ⟨p, hp, hMp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp (hK M hM_mem)
      rw [classSet_eq_conjClass_carrier_of_mem_validPairs hp,
        ConjClasses.mem_carrier_iff_mk_eq] at hMp
      exact ⟨p, hp, hMp.symm.trans hMK⟩
    · rintro ⟨p, hp, rfl⟩ M hM
      exact hasNoEigenvalue_of_mem_classSet hp ((ncard_conjClass_repOfPair hp).1 hM)
  have hinj : Set.InjOn (fun p : ZMod 7 × ZMod 7 ↦ ConjClasses.mk (repOfPair p))
      (validPairs : Set (ZMod 7 × ZMod 7)) := by
    intro p hp q hq hEq
    dsimp only at hEq
    by_contra hne
    have hmem : repOfPair p ∈ (ConjClasses.mk (repOfPair q)).carrier := by
      rw [← hEq]
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
    exact Set.disjoint_left.mp (classSet_disjoint hne)
      (repOfPair_mem_classSet hp) ((ncard_conjClass_repOfPair hq).1 hmem)
  rw [heq, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, card_validPairs]

/-! ### Trace-table counts and conjugacy class overview -/

private lemma ncard_classSet_union_two {a₁ b₁ a₂ b₂ : ZMod 7}
    (hne : (a₁, b₁) ≠ (a₂, b₂) := by decide)
    (h1 : (a₁, b₁) ∈ validPairs := by rw [validPairs_def]; decide)
    (h2 : (a₂, b₂) ∈ validPairs := by rw [validPairs_def]; decide) :
    (classSet a₁ b₁ ∪ classSet a₂ b₂).ncard = 197568 := by
  rw [Set.ncard_union_eq (classSet_disjoint hne) (Set.toFinite _) (Set.toFinite _),
    ncard_classSet_eq_of_mem_validPairs_val h1, ncard_classSet_eq_of_mem_validPairs_val h2]
  norm_num

private lemma ncard_classSet_union_three {a₁ b₁ a₂ b₂ a₃ b₃ : ZMod 7}
    (h12 : (a₁, b₁) ≠ (a₂, b₂) := by decide) (h13 : (a₁, b₁) ≠ (a₃, b₃) := by decide)
    (h23 : (a₂, b₂) ≠ (a₃, b₃) := by decide)
    (h1 : (a₁, b₁) ∈ validPairs := by rw [validPairs_def]; decide)
    (h2 : (a₂, b₂) ∈ validPairs := by rw [validPairs_def]; decide)
    (h3 : (a₃, b₃) ∈ validPairs := by rw [validPairs_def]; decide) :
    (classSet a₁ b₁ ∪ classSet a₂ b₂ ∪ classSet a₃ b₃).ncard = 296352 := by
  have hdisj : Disjoint (classSet a₁ b₁ ∪ classSet a₂ b₂) (classSet a₃ b₃) :=
    Set.disjoint_left.mpr fun _ h12' h3' ↦ h12'.elim
      (fun h1' ↦ Set.disjoint_left.mp (classSet_disjoint h13) h1' h3')
      (fun h2' ↦ Set.disjoint_left.mp (classSet_disjoint h23) h2' h3')
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    ncard_classSet_union_two h12 h1 h2, ncard_classSet_eq_of_mem_validPairs_val h3]
  norm_num

/-- Exact counts of eigenvalue-less matrices in `SL(3, ZMod 7)` by trace. -/
theorem ncard_traceNoEigenSet_vals :
    (traceNoEigenSet 0).ncard = 296352 ∧ (traceNoEigenSet 1).ncard = 296352 ∧
      (traceNoEigenSet 2).ncard = 296352 ∧ (traceNoEigenSet 3).ncard = 197568 ∧
      (traceNoEigenSet 4).ncard = 296352 ∧ (traceNoEigenSet 5).ncard = 197568 ∧
      (traceNoEigenSet 6).ncard = 197568 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [traceNoEigenSet_zero_eq]; exact ncard_classSet_union_three
  · rw [traceNoEigenSet_one_eq]; exact ncard_classSet_union_three
  · rw [traceNoEigenSet_two_eq]; exact ncard_classSet_union_three
  · rw [traceNoEigenSet_three_eq]; exact ncard_classSet_union_two
  · rw [traceNoEigenSet_four_eq]; exact ncard_classSet_union_three
  · rw [traceNoEigenSet_five_eq]; exact ncard_classSet_union_two
  · rw [traceNoEigenSet_six_eq]; exact ncard_classSet_union_two

/-- Overview of the `18` conjugacy classes of eigenvalue-less matrices in `SL(3, ZMod 7)`, their
uniform size `2 ^ 5 * 3 ^ 2 * 7 ^ 3`, their explicit identification with the `18` characteristic
polynomial sets `[i, j]` (`validPairs`, containing `[1, 5]`), and their partition into the `6`
order-`19` and `12` order-`57` classes. -/
theorem conjClassOverview :
    ({ K : ConjClasses SL(3, ZMod 7) | ∀ M ∈ K.carrier, HasNoEigenvalue M }.ncard = 18) ∧
      (∀ K : ConjClasses SL(3, ZMod 7), (∀ M ∈ K.carrier, HasNoEigenvalue M) →
        K.carrier.ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3) ∧
      (∀ p ∈ validPairs, ∃ K : ConjClasses SL(3, ZMod 7),
        K.carrier = classSet p.1 p.2 ∧ ∀ M ∈ K.carrier, HasNoEigenvalue M) ∧
      (∀ K : ConjClasses SL(3, ZMod 7), (∀ M ∈ K.carrier, HasNoEigenvalue M) →
        ∃ p ∈ validPairs, K.carrier = classSet p.1 p.2) ∧
      (∀ p ∈ order19Pairs, ∀ M ∈ classSet p.1 p.2, orderOf M = 19) ∧
      (∀ p ∈ order57Pairs, ∀ M ∈ classSet p.1 p.2, orderOf M = 57) := by
  refine ⟨ncard_noEigen_conjClasses_eq, fun K hK ↦ ?_, fun p hp ↦ ?_, fun K hK ↦ ?_,
    fun _ hp _ hM ↦ orderOf_eq_19_on_order19Pairs hp hM,
    fun _ hp _ hM ↦ orderOf_eq_57_on_order57Pairs hp hM⟩
  · obtain ⟨M, hMK⟩ := K.exists_rep
    have hM_mem : M ∈ K.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr hMK
    rw [← hMK]
    exact (ncard_conjClass_and_centralizer_of_hasNoEigenvalue (hK M hM_mem)).1
  · refine ⟨ConjClasses.mk (repOfPair p),
      (classSet_eq_conjClass_carrier_of_mem_validPairs hp).symm, fun M hM ↦ ?_⟩
    rw [← classSet_eq_conjClass_carrier_of_mem_validPairs hp] at hM
    exact hasNoEigenvalue_of_mem_classSet hp hM
  · obtain ⟨M, hMK⟩ := K.exists_rep
    have hM_mem : M ∈ K.carrier := ConjClasses.mem_carrier_iff_mk_eq.mpr hMK
    obtain ⟨p, hp, hMp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp (hK M hM_mem)
    rw [classSet_eq_conjClass_carrier_of_mem_validPairs hp,
      ConjClasses.mem_carrier_iff_mk_eq] at hMp
    exact ⟨p, hp, by rw [← hMK, hMp, ← classSet_eq_conjClass_carrier_of_mem_validPairs hp]⟩

end Papers.arxiv_2303_14393
