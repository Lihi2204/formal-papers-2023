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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.GroupSizes
public import Papers.arxiv_2303_14393.CharPolyAndScaling
public import Papers.arxiv_2303_14393.EigenvaluesExt
public import Papers.arxiv_2303_14393.ConjugacyPrelims
public import Papers.arxiv_2303_14393.ConjugacyClassification

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Power-Map Relations, Simultaneous Conjugacy, and `PSL(3, ZMod 7)`

This module formalizes the remaining conjugacy-class relations and projective consequences from
arXiv:2303.14393v1, all under standard Lean axioms:

- Existence of `18` pairwise commuting matrices representing all `18` eigenvalue-less classes.
- The `20`-power table for a trace-`1` order-`19` representative (`mat13Table`) and the
  `5/4`, `16/6`, `17/9` bijections `[1, 3] → [0, 2]`.
- Order-preserving, conjugation-equivariant power-map bijections on the `6` order-`19` classes
  (`order19Pairs`) and Frobenius/inversion bijections on all `18` eigenvalue-less classes
  (`validPairs`).
- Cyclic centralizer structure for eigenvalue-less matrices, the repaired commuting dichotomy
  excluding the full center of `SL(3, ZMod 7)`, and the repaired simultaneous conjugacy criterion.
- Collapse of the `18` classes in `SL(3, ZMod 7)` to `6` order-`19` conjugacy classes of size
  `2 ^ 5 * 3 ^ 2 * 7 ^ 3` in `PSL(3, ZMod 7)` together with their power-map cycle permutations.
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix Polynomial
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

/-! ### Eighteen commuting matrices across all eigenvalue-less classes -/

private lemma scalarTwo_eq_matM1_pow_38 : scalarTwo = matM1 ^ 38 := by
  calc
    scalarTwo = scalarFour * scalarFour := scalarFour_mul_scalarFour.symm
    _ = matM1 ^ 19 * matM1 ^ 19 := by rw [matM1_pow_19]
    _ = matM1 ^ 38 := by rw [← pow_add]

private lemma matM2_eq_matM1_pow_39 : matM2 = matM1 ^ 39 := by
  rw [matM2_def, scalarTwo_eq_matM1_pow_38, ← pow_succ]

private lemma matM3_eq_matM1_pow_20 : matM3 = matM1 ^ 20 := by
  rw [matM3_def, ← matM1_pow_19, ← pow_succ]

private lemma exists_pow_matM1_eq_repOfPair {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    ∃ k : ℕ, matM1 ^ k = repOfPair p := by
  have h1 : matM1 ^ 1 = matM1 := pow_one matM1
  have h2 : matM1 ^ 39 = matM2 := matM2_eq_matM1_pow_39.symm
  have h3 : matM1 ^ 20 = matM3 := matM3_eq_matM1_pow_20.symm
  have hpow (r : ℕ) : matM1 ^ (39 * r) = matM2 ^ r := by
    rw [pow_mul, h2]
  have hpow2 (r : ℕ) : matM1 ^ (38 + 39 * r) = scalarTwo * matM2 ^ r := by
    rw [pow_add, ← scalarTwo_eq_matM1_pow_38, hpow]
  have hpow4 (r : ℕ) : matM1 ^ (19 + 39 * r) = scalarFour * matM2 ^ r := by
    rw [pow_add, matM1_pow_19, hpow]
  rw [repOfPair_def]
  simp only [validPairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨20, h3⟩
  · exact ⟨39, h2⟩
  · exact ⟨1, h1⟩
  · exact ⟨19 + 39 * 8, hpow4 8⟩
  · exact ⟨39 * 6, hpow 6⟩
  · exact ⟨38 + 39 * 5, hpow2 5⟩
  · exact ⟨39 * 8, hpow 8⟩
  · exact ⟨38 + 39 * 6, hpow2 6⟩
  · exact ⟨19 + 39 * 5, hpow4 5⟩
  · exact ⟨39 * 15, hpow 15⟩
  · exact ⟨39 * 2, hpow 2⟩
  · exact ⟨38 + 39 * 8, hpow2 8⟩
  · exact ⟨39 * 5, hpow 5⟩
  · exact ⟨19 + 39 * 6, hpow4 6⟩
  · exact ⟨19 + 39 * 2, hpow4 2⟩
  · exact ⟨19 + 39 * 15, hpow4 15⟩
  · exact ⟨38 + 39 * 2, hpow2 2⟩
  · exact ⟨38 + 39 * 15, hpow2 15⟩

/-- There exist `18` pairwise commuting matrices in `SL(3, ZMod 7)`, one in each of the `18`
eigenvalue-less classes `classSet p.1 p.2` (`p ∈ validPairs`). -/
theorem exists_eighteen_commuting_distinct_classSet :
    ∃ S : Finset SL(3, ZMod 7),
      S.card = 18 ∧
      (∀ A ∈ S, ∀ B ∈ S, Commute A B) ∧
      (∀ p ∈ validPairs, ∃ M ∈ S, M ∈ classSet p.1 p.2) := by
  classical
  refine ⟨validPairs.image repOfPair, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, card_validPairs]
    intro p hp q hq heq
    by_contra hne
    have hpM := repOfPair_mem_classSet hp
    have hqM := repOfPair_mem_classSet hq
    rw [heq] at hpM
    exact Set.disjoint_left.mp (classSet_disjoint hne) hpM hqM
  · intro A hA B hB
    rcases Finset.mem_image.mp hA with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨q, hq, rfl⟩
    obtain ⟨k₁, hk₁⟩ := exists_pow_matM1_eq_repOfPair hp
    obtain ⟨k₂, hk₂⟩ := exists_pow_matM1_eq_repOfPair hq
    rw [← hk₁, ← hk₂]
    exact (Commute.refl matM1).pow_pow k₁ k₂
  · intro p hp
    exact ⟨repOfPair p, Finset.mem_image_of_mem _ hp, repOfPair_mem_classSet hp⟩

/-! ### Table 2 and Section 7.11 power bijections between `[1, 3]` and `[0, 2]` -/

/-- Representative matrix in `[1, 3]` used in Table 2. -/
def mat13Table : SL(3, ZMod 7) :=
  ⟨mat3 0 1 (-3) 0 1 (-2) 1 0 0, by rw [det_mat3]; decide⟩

/-- Entrywise formula for `mat13Table`. -/
lemma coe_mat13Table :
    (mat13Table : Matrix (Fin 3) (Fin 3) (ZMod 7)) = mat3 0 1 (-3) 0 1 (-2) 1 0 0 := by rfl

/-- `mat13Table` agrees with `mat13` in `SL(3, ZMod 7)`. -/
lemma mat13Table_eq_mat13 : mat13Table = mat13 := by
  apply Subtype.ext
  rw [coe_mat13Table, coe_mat13]
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22] <;>
    decide

theorem coe_mat13Table_pow_1 :
    ((mat13Table ^ 1 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 1 (-3) 0 1 (-2) 1 0 0 := by rw [pow_one, coe_mat13Table]
theorem coe_mat13Table_pow_2 :
    ((mat13Table ^ 2 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-3) 1 (-2) (-2) 1 (-2) 0 1 (-3) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_1, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_3 :
    ((mat13Table ^ 3 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-2) (-2) 0 (-2) (-1) (-3) (-3) 1 (-2) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_2, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_4 :
    ((mat13Table ^ 4 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 3 3 (-3) (-3) 1 (-2) (-2) 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_3, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_5 :
    ((mat13Table ^ 5 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 3 3 1 1 1 1 0 3 3 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_4, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_6 :
    ((mat13Table ^ 6 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 (-1) (-1) 1 2 2 3 3 1 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_5, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_7 :
    ((mat13Table ^ 7 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-1) 0 (-1) 2 3 0 1 (-1) (-1) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_6, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_8 :
    ((mat13Table ^ 8 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-1) (-1) 3 0 (-2) 2 (-1) 0 (-1) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_7, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_9 :
    ((mat13Table ^ 9 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 3 (-2) (-2) 2 (-2) (-3) (-1) (-1) 3 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_8, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_10 :
    ((mat13Table ^ 10 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-2) 1 2 (-3) 0 (-2) 3 (-2) (-2) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_9, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_11 :
    ((mat13Table ^ 11 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 2 (-1) (-3) (-2) (-3) 2 (-2) 1 2 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_10, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_12 :
    ((mat13Table ^ 12 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-3) 1 3 2 2 (-2) 2 (-1) (-3) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_11, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_13 :
    ((mat13Table ^ 13 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 3 (-2) 0 (-2) (-3) (-3) (-3) 1 3 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_12, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_14 :
    ((mat13Table ^ 14 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 1 2 (-3) 2 (-2) 3 (-2) 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_13, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_15 :
    ((mat13Table ^ 15 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 2 1 (-2) (-2) (-1) (-2) 0 1 2 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_14, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_16 :
    ((mat13Table ^ 16 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-2) 3 (-1) (-2) (-3) 1 2 1 (-2) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_15, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_17 :
    ((mat13Table ^ 17 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 (-1) 1 0 1 2 (-2) (-2) 3 (-1) := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_16, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_18 :
    ((mat13Table ^ 18 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 0 1 (-2) 3 0 (-1) 1 0 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_17, coe_mat13Table, mat3_mul]
  congr 1
theorem coe_mat13Table_pow_19 :
    ((mat13Table ^ 19 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 1 0 0 0 1 0 0 0 1 := by
  rw [pow_succ, SpecialLinearGroup.coe_mul, coe_mat13Table_pow_18, coe_mat13Table, mat3_mul]
  congr 1

/-- `mat13Table ^ 19 = 1` in `SL(3, ZMod 7)`. -/
theorem mat13Table_pow_19 : mat13Table ^ 19 = 1 := by
  apply Subtype.ext
  rw [coe_mat13Table_pow_19, SpecialLinearGroup.coe_one]
  exact mat3_diag_eq_scalar rfl

/-- `mat13Table ^ 20 = mat13Table` in `SL(3, ZMod 7)`. -/
theorem mat13Table_pow_20 : mat13Table ^ 20 = mat13Table := by
  rw [pow_succ, mat13Table_pow_19, one_mul]

/-- Entrywise formula for `mat13Table ^ 20`. -/
theorem coe_mat13Table_pow_20 :
    ((mat13Table ^ 20 : SL(3, ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) =
      mat3 0 1 (-3) 0 1 (-2) 1 0 0 := by
  rw [mat13Table_pow_20, coe_mat13Table]

/-- `mat13Table` has order `19`. -/
theorem orderOf_mat13Table : orderOf mat13Table = 19 := by
  rw [mat13Table_eq_mat13]
  exact orderOf_mat13

theorem mat13Table_pow_1_mem_classSet : mat13Table ^ 1 ∈ classSet 1 3 := mcs coe_mat13Table_pow_1
theorem mat13Table_pow_2_mem_classSet : mat13Table ^ 2 ∈ classSet 2 0 := mcs coe_mat13Table_pow_2
theorem mat13Table_pow_3_mem_classSet : mat13Table ^ 3 ∈ classSet 2 0 := mcs coe_mat13Table_pow_3
theorem mat13Table_pow_4_mem_classSet : mat13Table ^ 4 ∈ classSet 4 3 := mcs coe_mat13Table_pow_4
theorem mat13Table_pow_5_mem_classSet : mat13Table ^ 5 ∈ classSet 0 2 := mcs coe_mat13Table_pow_5
theorem mat13Table_pow_6_mem_classSet : mat13Table ^ 6 ∈ classSet 4 3 := mcs coe_mat13Table_pow_6
theorem mat13Table_pow_7_mem_classSet : mat13Table ^ 7 ∈ classSet 1 3 := mcs coe_mat13Table_pow_7
theorem mat13Table_pow_8_mem_classSet : mat13Table ^ 8 ∈ classSet 3 1 := mcs coe_mat13Table_pow_8
theorem mat13Table_pow_9_mem_classSet : mat13Table ^ 9 ∈ classSet 4 3 := mcs coe_mat13Table_pow_9
theorem mat13Table_pow_10_mem_classSet : mat13Table ^ 10 ∈ classSet 3 4 :=
  mcs coe_mat13Table_pow_10
theorem mat13Table_pow_11_mem_classSet : mat13Table ^ 11 ∈ classSet 1 3 :=
  mcs coe_mat13Table_pow_11
theorem mat13Table_pow_12_mem_classSet : mat13Table ^ 12 ∈ classSet 3 1 :=
  mcs coe_mat13Table_pow_12
theorem mat13Table_pow_13_mem_classSet : mat13Table ^ 13 ∈ classSet 3 4 :=
  mcs coe_mat13Table_pow_13
theorem mat13Table_pow_14_mem_classSet : mat13Table ^ 14 ∈ classSet 2 0 :=
  mcs coe_mat13Table_pow_14
theorem mat13Table_pow_15_mem_classSet : mat13Table ^ 15 ∈ classSet 3 4 :=
  mcs coe_mat13Table_pow_15
theorem mat13Table_pow_16_mem_classSet : mat13Table ^ 16 ∈ classSet 0 2 :=
  mcs coe_mat13Table_pow_16
theorem mat13Table_pow_17_mem_classSet : mat13Table ^ 17 ∈ classSet 0 2 :=
  mcs coe_mat13Table_pow_17
theorem mat13Table_pow_18_mem_classSet : mat13Table ^ 18 ∈ classSet 3 1 :=
  mcs coe_mat13Table_pow_18
theorem mat13Table_pow_19_mem_classSet : mat13Table ^ 19 ∈ classSet 3 3 := by
  rw [mat13Table_pow_19]; exact one_mem_classSet_3_3
theorem mat13Table_pow_20_mem_classSet : mat13Table ^ 20 ∈ classSet 1 3 := by
  rw [mat13Table_pow_20, ← pow_one mat13Table]; exact mat13Table_pow_1_mem_classSet

/-! ### Section 4.1 power-map bijections and equivariance -/

/-- Raising to the `k`-th power commutes with conjugation in any group. -/
theorem pow_equivariant_conj {G : Type*} [Group G] (g M : G) (k : ℕ) :
    g * M ^ k * g⁻¹ = (g * M * g⁻¹) ^ k :=
  conj_pow.symm

private lemma order19Pair_valid {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs) :
    p ∈ validPairs := by
  rw [← order19Pairs_union_order57Pairs]
  exact Finset.mem_union_left _ hp

private lemma pow_bijOn_of_rep_mem {p q : ZMod 7 × ZMod 7}
    (hp : p ∈ validPairs) (hq : q ∈ validPairs) {k : ℕ}
    (hcop : Nat.Coprime k (orderOf (repOfPair p)))
    (hmem : (repOfPair p) ^ k ∈ classSet q.1 q.2) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) (classSet q.1 q.2) := by
  have h2 : 2 ≤ orderOf (repOfPair p) := by
    rcases orderOf_eq_19_or_57_of_noEigen
        (hasNoEigenvalue_of_mem_classSet hp (repOfPair_mem_classSet hp)) with h19 | h57 <;> omega
  have hconj_eq : (ConjClasses.mk ((repOfPair p) ^ k)).carrier = classSet q.1 q.2 := by
    rw [classSet_eq_conjClass_carrier_of_mem_validPairs hq]
    have hm : (repOfPair p) ^ k ∈ (ConjClasses.mk (repOfPair q)).carrier := by
      rwa [← classSet_eq_conjClass_carrier_of_mem_validPairs hq]
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hm
    rw [hm]
  have himg : ((fun M : SL(3, ZMod 7) ↦ M ^ k) '' classSet p.1 p.2) = classSet q.1 q.2 := by
    rw [classSet_eq_conjClass_carrier_of_mem_validPairs hp,
      (conjClass_pow_same_size (repOfPair p) h2 rfl hcop).1, hconj_eq]
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have hinj : Set.InjOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) := by
    intro M₁ hM₁ M₂ hM₂ heq
    dsimp only at heq
    have hc1 : IsConj M₁ (repOfPair p) := ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp
        ((classSet_eq_conjClass_carrier_of_mem_validPairs hp) ▸ hM₁))
    have hc2 : IsConj M₂ (repOfPair p) := ConjClasses.mk_eq_mk_iff_isConj.mp
      (ConjClasses.mem_carrier_iff_mk_eq.mp
        ((classSet_eq_conjClass_carrier_of_mem_validPairs hp) ▸ hM₂))
    have hpow_id (M : SL(3, ZMod 7)) (hordM : orderOf M = orderOf (repOfPair p)) :
        (M ^ k) ^ t = M := by
      rw [← pow_mul, ← pow_mod_orderOf, hordM, ht, pow_one]
    rw [← hpow_id M₁ (orderOf_eq_of_isConj hc1), heq, hpow_id M₂ (orderOf_eq_of_isConj hc2)]
  refine ⟨fun M hM ↦ ?_, hinj, fun N hN ↦ ?_⟩
  · rw [← himg]; exact ⟨M, hM, rfl⟩
  · rw [← himg] at hN; exact hN

private lemma pow_bijOn_order19_of_rep_mem {p q : ZMod 7 × ZMod 7}
    (hp : p ∈ order19Pairs) (hq : q ∈ order19Pairs) {k : ℕ}
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18) (hmem : (repOfPair p) ^ k ∈ classSet q.1 q.2) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) (classSet q.1 q.2) := by
  have hpv := order19Pair_valid hp
  have hqv := order19Pair_valid hq
  have hord : orderOf (repOfPair p) = 19 :=
    orderOf_eq_19_on_order19Pairs hp (repOfPair_mem_classSet hpv)
  have hcop : Nat.Coprime k (orderOf (repOfPair p)) := by
    rw [hord]
    exact ((Fact.out : Nat.Prime 19).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  exact pow_bijOn_of_rep_mem hpv hqv hcop hmem

/-- The `5/4`, `16/6`, and `17/9` power-map bijections between `[1, 3]` and `[0, 2]`. -/
theorem table2_bijOn_1_3_and_0_2 :
    (Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 5) (classSet 1 3) (classSet 0 2) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 4) (classSet 0 2) (classSet 1 3) ∧
     (∀ M ∈ classSet 1 3, (M ^ 5) ^ 4 = M) ∧
     (∀ N ∈ classSet 0 2, (N ^ 4) ^ 5 = N)) ∧
    (Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 16) (classSet 1 3) (classSet 0 2) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 6) (classSet 0 2) (classSet 1 3) ∧
     (∀ M ∈ classSet 1 3, (M ^ 16) ^ 6 = M) ∧
     (∀ N ∈ classSet 0 2, (N ^ 6) ^ 16 = N)) ∧
    (Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 17) (classSet 1 3) (classSet 0 2) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 9) (classSet 0 2) (classSet 1 3) ∧
     (∀ M ∈ classSet 1 3, (M ^ 17) ^ 9 = M) ∧
     (∀ N ∈ classSet 0 2, (N ^ 9) ^ 17 = N)) := by
  have h13 : ((1 : ZMod 7), (3 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have h02 : ((0 : ZMod 7), (2 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hrep13 : repOfPair (1, 3) = matM2 ^ 6 := by rw [repOfPair_def]; rfl
  have hrep02 : repOfPair (0, 2) = matM2 := by rw [repOfPair_def]; rfl
  have hmod (k : ℕ) : matM2 ^ k = matM2 ^ (k % 19) := by
    rw [← pow_mod_orderOf, orderOf_matM2]
  have hinv_id (a b : ℕ) (hab : (a * b) % 19 = 1) {p : ZMod 7 × ZMod 7}
      (hp : p ∈ order19Pairs) {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) :
      (M ^ a) ^ b = M := by
    rw [← pow_mul, ← pow_mod_orderOf, orderOf_eq_19_on_order19Pairs hp hM, hab, pow_one]
  refine ⟨⟨?_, ?_, fun _ hM ↦ hinv_id 5 4 (by decide) h13 hM,
      fun _ hN ↦ hinv_id 4 5 (by decide) h02 hN⟩,
    ⟨?_, ?_, fun _ hM ↦ hinv_id 16 6 (by decide) h13 hM,
      fun _ hN ↦ hinv_id 6 16 (by decide) h02 hN⟩,
    ⟨?_, ?_, fun _ hM ↦ hinv_id 17 9 (by decide) h13 hM,
      fun _ hN ↦ hinv_id 9 17 (by decide) h02 hN⟩⟩
  · refine pow_bijOn_order19_of_rep_mem h13 h02 (by decide) (by decide) ?_
    rw [hrep13, ← pow_mul, hmod]; exact matM2_pow_11_mem_classSet
  · refine pow_bijOn_order19_of_rep_mem h02 h13 (by decide) (by decide) ?_
    rw [hrep02]; exact matM2_pow_4_mem_classSet
  · refine pow_bijOn_order19_of_rep_mem h13 h02 (by decide) (by decide) ?_
    rw [hrep13, ← pow_mul, hmod]; exact matM2_pow_1_mem_classSet
  · refine pow_bijOn_order19_of_rep_mem h02 h13 (by decide) (by decide) ?_
    rw [hrep02]; exact matM2_pow_6_mem_classSet
  · refine pow_bijOn_order19_of_rep_mem h13 h02 (by decide) (by decide) ?_
    rw [hrep13, ← pow_mul, hmod]; exact matM2_pow_7_mem_classSet
  · refine pow_bijOn_order19_of_rep_mem h02 h13 (by decide) (by decide) ?_
    rw [hrep02]; exact matM2_pow_9_mem_classSet

/-- Target class in `order19Pairs` under the `k`-th power map (`1 ≤ k ≤ 18`). -/
def order19PowTarget (k : ℕ) (p : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  if k = 2 ∨ k = 3 ∨ k = 14 then
    if p = (3, 4) then (1, 3) else if p = (1, 3) then (2, 0)
    else if p = (2, 0) then (4, 3) else if p = (4, 3) then (3, 1)
    else if p = (3, 1) then (0, 2) else (3, 4)
  else if k = 10 ∨ k = 13 ∨ k = 15 then
    if p = (0, 2) then (3, 1) else if p = (3, 1) then (4, 3)
    else if p = (4, 3) then (2, 0) else if p = (2, 0) then (1, 3)
    else if p = (1, 3) then (3, 4) else (0, 2)
  else if k = 4 ∨ k = 6 ∨ k = 9 then
    if p = (3, 4) then (2, 0) else if p = (2, 0) then (3, 1)
    else if p = (3, 1) then (3, 4) else if p = (1, 3) then (4, 3)
    else if p = (4, 3) then (0, 2) else (1, 3)
  else if k = 5 ∨ k = 16 ∨ k = 17 then
    if p = (3, 1) then (2, 0) else if p = (2, 0) then (3, 4)
    else if p = (3, 4) then (3, 1) else if p = (0, 2) then (4, 3)
    else if p = (4, 3) then (1, 3) else (0, 2)
  else if k = 8 ∨ k = 12 ∨ k = 18 then (p.2, p.1)
  else p

/-- Definitional formula for `order19PowTarget`. -/
lemma order19PowTarget_def (k : ℕ) (p : ZMod 7 × ZMod 7) :
    order19PowTarget k p =
      if k = 2 ∨ k = 3 ∨ k = 14 then
        if p = (3, 4) then (1, 3) else if p = (1, 3) then (2, 0)
        else if p = (2, 0) then (4, 3) else if p = (4, 3) then (3, 1)
        else if p = (3, 1) then (0, 2) else (3, 4)
      else if k = 10 ∨ k = 13 ∨ k = 15 then
        if p = (0, 2) then (3, 1) else if p = (3, 1) then (4, 3)
        else if p = (4, 3) then (2, 0) else if p = (2, 0) then (1, 3)
        else if p = (1, 3) then (3, 4) else (0, 2)
      else if k = 4 ∨ k = 6 ∨ k = 9 then
        if p = (3, 4) then (2, 0) else if p = (2, 0) then (3, 1)
        else if p = (3, 1) then (3, 4) else if p = (1, 3) then (4, 3)
        else if p = (4, 3) then (0, 2) else (1, 3)
      else if k = 5 ∨ k = 16 ∨ k = 17 then
        if p = (3, 1) then (2, 0) else if p = (2, 0) then (3, 4)
        else if p = (3, 4) then (3, 1) else if p = (0, 2) then (4, 3)
        else if p = (4, 3) then (1, 3) else (0, 2)
      else if k = 8 ∨ k = 12 ∨ k = 18 then (p.2, p.1)
      else p := by rfl

private lemma order19PowTarget_mem {k : ℕ} {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs) :
    order19PowTarget k p ∈ order19Pairs := by
  have hm02 : ((0 : ZMod 7), (2 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hm13 : ((1 : ZMod 7), (3 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hm20 : ((2 : ZMod 7), (0 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hm31 : ((3 : ZMod 7), (1 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hm34 : ((3 : ZMod 7), (4 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  have hm43 : ((4 : ZMod 7), (3 : ZMod 7)) ∈ order19Pairs := by rw [order19Pairs_def]; decide
  rw [order19PowTarget_def]
  by_cases h1 : k = 2 ∨ k = 3 ∨ k = 14
  · simp only [h1, ite_true]
    split_ifs <;> assumption
  · simp only [h1, ite_false]
    by_cases h2 : k = 10 ∨ k = 13 ∨ k = 15
    · simp only [h2, ite_true]
      split_ifs <;> assumption
    · simp only [h2, ite_false]
      by_cases h3 : k = 4 ∨ k = 6 ∨ k = 9
      · simp only [h3, ite_true]
        split_ifs <;> assumption
      · simp only [h3, ite_false]
        by_cases h4 : k = 5 ∨ k = 16 ∨ k = 17
        · simp only [h4, ite_true]
          split_ifs <;> assumption
        · simp only [h4, ite_false]
          by_cases h5 : k = 8 ∨ k = 12 ∨ k = 18
          · simp only [h5, ite_true]
            rw [order19Pairs_def] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
          · simp only [h5, ite_false]
            exact hp

private lemma matM2_pow_mem_of_mod {m : ℕ} {a b : ZMod 7}
    (hm : m % 19 ≠ 0)
    (h : (m % 19 = 1 → (a, b) = (0, 2)) ∧ (m % 19 = 2 → (a, b) = (3, 4)) ∧
      (m % 19 = 3 → (a, b) = (3, 4)) ∧ (m % 19 = 4 → (a, b) = (1, 3)) ∧
      (m % 19 = 5 → (a, b) = (4, 3)) ∧ (m % 19 = 6 → (a, b) = (1, 3)) ∧
      (m % 19 = 7 → (a, b) = (0, 2)) ∧ (m % 19 = 8 → (a, b) = (2, 0)) ∧
      (m % 19 = 9 → (a, b) = (1, 3)) ∧ (m % 19 = 10 → (a, b) = (3, 1)) ∧
      (m % 19 = 11 → (a, b) = (0, 2)) ∧ (m % 19 = 12 → (a, b) = (2, 0)) ∧
      (m % 19 = 13 → (a, b) = (3, 1)) ∧ (m % 19 = 14 → (a, b) = (3, 4)) ∧
      (m % 19 = 15 → (a, b) = (3, 1)) ∧ (m % 19 = 16 → (a, b) = (4, 3)) ∧
      (m % 19 = 17 → (a, b) = (4, 3)) ∧ (m % 19 = 18 → (a, b) = (2, 0))) :
    matM2 ^ m ∈ classSet a b := by
  have hlt : m % 19 < 19 := Nat.mod_lt m (by decide)
  have hmod : matM2 ^ m = matM2 ^ (m % 19) := by rw [← pow_mod_orderOf, orderOf_matM2]
  rw [hmod]
  interval_cases hmv : m % 19
  · exact absurd rfl hm
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.1 rfl); exact matM2_pow_1_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.1 rfl); exact matM2_pow_2_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.1 rfl); exact matM2_pow_3_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.1 rfl); exact matM2_pow_4_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.1 rfl); exact matM2_pow_5_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.1 rfl); exact matM2_pow_6_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.1 rfl); exact matM2_pow_7_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.1 rfl); exact matM2_pow_8_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.1 rfl); exact matM2_pow_9_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.1 rfl); exact matM2_pow_10_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_11_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_12_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_13_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_14_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_15_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_16_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
    exact matM2_pow_17_mem_classSet
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl)
    exact matM2_pow_18_mem_classSet

private lemma val_0 : (0 : ZMod 7).val = 0 := by decide
private lemma val_1 : (1 : ZMod 7).val = 1 := by decide
private lemma val_2 : (2 : ZMod 7).val = 2 := by decide
private lemma val_3 : (3 : ZMod 7).val = 3 := by decide
private lemma val_4 : (4 : ZMod 7).val = 4 := by decide

private lemma repOfPair_pow_target_order19 {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs)
    {k : ℕ} (hk1 : 1 ≤ k) (hk18 : k ≤ 18) :
    (repOfPair p) ^ k ∈ classSet (order19PowTarget k p).1 (order19PowTarget k p).2 := by
  have hk_lt : k < 19 := by omega
  have hcheck : ∀ r : ℕ, 1 ≤ r → r ≤ 18 → (r * k) % 19 ≠ 0 := fun r hr1 hr18 h0 ↦ by
    have hp19 : Nat.Prime 19 := Fact.out
    rcases hp19.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h | h <;>
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  simp only [order19Pairs_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show repOfPair (0, 2) = matM2 ^ 1 by
      rw [repOfPair_def, pow_one]; dsimp only; rw [val_0, val_2]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 1 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide
  · rw [show repOfPair (1, 3) = matM2 ^ 6 by
      rw [repOfPair_def]; dsimp only; rw [val_1, val_3]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 6 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide
  · rw [show repOfPair (2, 0) = matM2 ^ 8 by
      rw [repOfPair_def]; dsimp only; rw [val_2, val_0]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 8 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide
  · rw [show repOfPair (3, 1) = matM2 ^ 15 by
      rw [repOfPair_def]; dsimp only; rw [val_3, val_1]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 15 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide
  · rw [show repOfPair (3, 4) = matM2 ^ 2 by
      rw [repOfPair_def]; dsimp only; rw [val_3, val_4]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 2 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide
  · rw [show repOfPair (4, 3) = matM2 ^ 5 by
      rw [repOfPair_def]; dsimp only; rw [val_4, val_3]; rfl, ← pow_mul]
    refine matM2_pow_mem_of_mod (hcheck 5 (by decide) (by decide)) ?_
    interval_cases k <;> rw [order19PowTarget_def] <;> decide

/-- For every `p ∈ order19Pairs` and `1 ≤ k ≤ 18`, `M ↦ M ^ k` maps `classSet p.1 p.2`
bijectively onto `classSet (order19PowTarget k p).1 (order19PowTarget k p).2`. -/
theorem pow_bijOn_classSet_order19 {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs)
    {k : ℕ} (hk1 : 1 ≤ k) (hk18 : k ≤ 18) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2)
      (classSet (order19PowTarget k p).1 (order19PowTarget k p).2) :=
  pow_bijOn_order19_of_rep_mem hp (order19PowTarget_mem hp) hk1 hk18
    (repOfPair_pow_target_order19 hp hk1 hk18)

private lemma pow_bijOn_explicit_pair {k : ℕ} (p q : ZMod 7 × ZMod 7)
    (hp : p ∈ order19Pairs := by rw [order19Pairs_def]; decide)
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (ht : order19PowTarget k p = q := by rw [order19PowTarget_def]; decide) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) (classSet q.1 q.2) := by
  have h := pow_bijOn_classSet_order19 hp hk1 hk18
  rwa [ht] at h

/-- For `k ∈ {2, 3, 14}`, `M ↦ M ^ k` induces the `6`-cycle
`[3,4] → [1,3] → [2,0] → [4,3] → [3,1] → [0,2] → [3,4]` on `order19Pairs`. -/
theorem pow_bijOn_sixCycle_fwd {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 14) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 4) (classSet 1 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 1 3) (classSet 2 0) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 2 0) (classSet 4 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 4 3) (classSet 3 1) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 1) (classSet 0 2) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 0 2) (classSet 3 4) := by
  rcases hk with rfl | rfl | rfl <;>
    exact ⟨pow_bijOn_explicit_pair (3, 4) (1, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (1, 3) (2, 0) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (2, 0) (4, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (4, 3) (3, 1) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (3, 1) (0, 2) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (0, 2) (3, 4) (hk1 := by decide) (hk18 := by decide)⟩

/-- For `k ∈ {10, 13, 15}`, `M ↦ M ^ k` induces the inverse `6`-cycle
`[0,2] → [3,1] → [4,3] → [2,0] → [1,3] → [3,4] → [0,2]` on `order19Pairs`. -/
theorem pow_bijOn_sixCycle_rev {k : ℕ} (hk : k = 10 ∨ k = 13 ∨ k = 15) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 0 2) (classSet 3 1) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 1) (classSet 4 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 4 3) (classSet 2 0) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 2 0) (classSet 1 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 1 3) (classSet 3 4) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 4) (classSet 0 2) := by
  rcases hk with rfl | rfl | rfl <;>
    exact ⟨pow_bijOn_explicit_pair (0, 2) (3, 1) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (3, 1) (4, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (4, 3) (2, 0) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (2, 0) (1, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (1, 3) (3, 4) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (3, 4) (0, 2) (hk1 := by decide) (hk18 := by decide)⟩

/-- For `k ∈ {1, 7, 11}`, `M ↦ M ^ k` fixes each of the `6` order-`19` classes, with `7` and
`11` mutual inverses on `order19Pairs`. -/
theorem pow_bijOn_order19_id {k : ℕ} (hk : k = 1 ∨ k = 7 ∨ k = 11) :
    (∀ p ∈ order19Pairs,
      Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) (classSet p.1 p.2)) ∧
    (∀ p ∈ order19Pairs, ∀ M ∈ classSet p.1 p.2,
      (M ^ 7) ^ 11 = M ∧ (M ^ 11) ^ 7 = M) := by
  refine ⟨fun p hp ↦ ?_, fun p hp M hM ↦ ?_⟩
  · have ht : order19PowTarget k p = p := by
      have h1 : ¬ (k = 2 ∨ k = 3 ∨ k = 14) := by rcases hk with rfl | rfl | rfl <;> decide
      have h2 : ¬ (k = 10 ∨ k = 13 ∨ k = 15) := by rcases hk with rfl | rfl | rfl <;> decide
      have h3 : ¬ (k = 4 ∨ k = 6 ∨ k = 9) := by rcases hk with rfl | rfl | rfl <;> decide
      have h4 : ¬ (k = 5 ∨ k = 16 ∨ k = 17) := by rcases hk with rfl | rfl | rfl <;> decide
      have h5 : ¬ (k = 8 ∨ k = 12 ∨ k = 18) := by rcases hk with rfl | rfl | rfl <;> decide
      rw [order19PowTarget_def]
      simp only [h1, h2, h3, h4, h5, ite_false]
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    have h := pow_bijOn_classSet_order19 hp hk1 hk18
    rwa [ht] at h
  · have h19 := orderOf_eq_19_on_order19Pairs hp hM
    exact ⟨by rw [← pow_mul, ← pow_mod_orderOf, h19, show 7 * 11 % 19 = 1 by decide, pow_one],
      by rw [← pow_mul, ← pow_mod_orderOf, h19, show 11 * 7 % 19 = 1 by decide, pow_one]⟩

/-- For `k ∈ {4, 6, 9}`, `M ↦ M ^ k` induces two `3`-cycles `[3,4] → [2,0] → [3,1] → [3,4]` and
`[1,3] → [4,3] → [0,2] → [1,3]`. -/
theorem pow_bijOn_threeCycles_fwd {k : ℕ} (hk : k = 4 ∨ k = 6 ∨ k = 9) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 4) (classSet 2 0) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 2 0) (classSet 3 1) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 1) (classSet 3 4) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 1 3) (classSet 4 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 4 3) (classSet 0 2) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 0 2) (classSet 1 3) := by
  rcases hk with rfl | rfl | rfl <;>
    exact ⟨pow_bijOn_explicit_pair (3, 4) (2, 0) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (2, 0) (3, 1) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (3, 1) (3, 4) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (1, 3) (4, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (4, 3) (0, 2) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (0, 2) (1, 3) (hk1 := by decide) (hk18 := by decide)⟩

/-- For `k ∈ {5, 16, 17}`, `M ↦ M ^ k` induces the inverse two `3`-cycles
`[3,1] → [2,0] → [3,4] → [3,1]` and `[0,2] → [4,3] → [1,3] → [0,2]`. -/
theorem pow_bijOn_threeCycles_rev {k : ℕ} (hk : k = 5 ∨ k = 16 ∨ k = 17) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 1) (classSet 2 0) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 2 0) (classSet 3 4) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 4) (classSet 3 1) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 0 2) (classSet 4 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 4 3) (classSet 1 3) ∧
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 1 3) (classSet 0 2) := by
  rcases hk with rfl | rfl | rfl <;>
    exact ⟨pow_bijOn_explicit_pair (3, 1) (2, 0) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (2, 0) (3, 4) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (3, 4) (3, 1) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (0, 2) (4, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (4, 3) (1, 3) (hk1 := by decide) (hk18 := by decide),
      pow_bijOn_explicit_pair (1, 3) (0, 2) (hk1 := by decide) (hk18 := by decide)⟩

/-- For `k ∈ {8, 12, 18}`, `M ↦ M ^ k` swaps the three transposed pairs `[3,4] ↔ [4,3]`,
`[1,3] ↔ [3,1]`, and `[2,0] ↔ [0,2]`, with `8` and `12` inverses and `18` self-inverse on
`order19Pairs`. -/
theorem pow_bijOn_twoCycles {k : ℕ} (hk : k = 8 ∨ k = 12 ∨ k = 18) :
    (Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 4) (classSet 4 3) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 4 3) (classSet 3 4) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 1 3) (classSet 3 1) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 3 1) (classSet 1 3) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 2 0) (classSet 0 2) ∧
     Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet 0 2) (classSet 2 0)) ∧
    (∀ p ∈ order19Pairs, ∀ M ∈ classSet p.1 p.2,
      (M ^ 8) ^ 12 = M ∧ (M ^ 12) ^ 8 = M ∧ (M ^ 18) ^ 18 = M ∧ M ^ 18 = M⁻¹) := by
  refine ⟨?_, fun p hp M hM ↦ ?_⟩
  · rcases hk with rfl | rfl | rfl <;>
      exact ⟨pow_bijOn_explicit_pair (3, 4) (4, 3) (hk1 := by decide) (hk18 := by decide),
        pow_bijOn_explicit_pair (4, 3) (3, 4) (hk1 := by decide) (hk18 := by decide),
        pow_bijOn_explicit_pair (1, 3) (3, 1) (hk1 := by decide) (hk18 := by decide),
        pow_bijOn_explicit_pair (3, 1) (1, 3) (hk1 := by decide) (hk18 := by decide),
        pow_bijOn_explicit_pair (2, 0) (0, 2) (hk1 := by decide) (hk18 := by decide),
        pow_bijOn_explicit_pair (0, 2) (2, 0) (hk1 := by decide) (hk18 := by decide)⟩
  · have h19 := orderOf_eq_19_on_order19Pairs hp hM
    have hpow19 : M ^ 19 = 1 := h19 ▸ pow_orderOf_eq_one M
    have hinv : M ^ 18 = M⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hpow19])
    exact ⟨by rw [← pow_mul, ← pow_mod_orderOf, h19, show 8 * 12 % 19 = 1 by decide, pow_one],
      by rw [← pow_mul, ← pow_mod_orderOf, h19, show 12 * 8 % 19 = 1 by decide, pow_one],
      by rw [← pow_mul, ← pow_mod_orderOf, h19, show 18 * 18 % 19 = 1 by decide, pow_one],
      hinv⟩

private lemma pow_57_eq_one_of_hasNoEigenvalue {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M) :
    M ^ 57 = 1 := by
  rcases orderOf_eq_19_or_57_of_noEigen hM with h19 | h57
  · rw [show (57 : ℕ) = 19 * 3 from rfl, pow_mul, ← h19, pow_orderOf_eq_one, one_pow]
  · rw [← h57, pow_orderOf_eq_one]

private lemma pow_7_mem_same_classSet {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) : M ^ 7 ∈ classSet p.1 p.2 := by
  have hno : HasNoEigenvalue M := hasNoEigenvalue_of_mem_classSet hp hM
  obtain ⟨lam, _, h12, h13, h23, hcharM, hlam1, hlam2, hlam3, _, hlam57, _, _⟩ :=
    exists_extMatrix_eigenvalue_frobenius_orbit M hno
  obtain ⟨v1, hv1⟩ := hlam1.exists_hasEigenvector
  obtain ⟨v2, hv2⟩ := hlam2.exists_hasEigenvector
  obtain ⟨v3, hv3⟩ := hlam3.exists_hasEigenvector
  have heig7 (v : Fin 3 → GaloisField 7 3) (μ : GaloisField 7 3)
      (hv : Module.End.HasEigenvector (Matrix.toLin' (extMatrix M)) μ v) :
      Module.End.HasEigenvalue (Matrix.toLin' (extMatrix (M ^ 7))) (μ ^ 7) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      (hasEigenvector_pow_ext hv.2 (by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul) 7).1
  have hroot (μ : GaloisField 7 3)
      (h : Module.End.HasEigenvalue (Matrix.toLin' (extMatrix (M ^ 7))) μ) :
      (extMatrix (M ^ 7)).charpoly.IsRoot μ := by
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      Matrix.mem_spectrum_iff_isRoot_charpoly] at h
    exact h
  have h343 : (lam ^ 49) ^ 7 = lam := by
    calc (lam ^ 49) ^ 7 = lam ^ (57 * 6 + 1) := by ring
      _ = (lam ^ 57) ^ 6 * lam := by rw [pow_add, pow_mul, pow_one]
      _ = lam := by rw [hlam57, one_pow, one_mul]
  have hr1 : (extMatrix (M ^ 7)).charpoly.IsRoot (lam ^ 7) := hroot _ (heig7 v1 lam hv1)
  have hr2 : (extMatrix (M ^ 7)).charpoly.IsRoot (lam ^ 49) :=
    hroot _ (by simpa [← pow_mul] using heig7 v2 (lam ^ 7) hv2)
  have hr3 : (extMatrix (M ^ 7)).charpoly.IsRoot lam :=
    hroot _ (by simpa [h343] using heig7 v3 (lam ^ 49) hv3)
  have hdvd : (X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49)) ∣
      (extMatrix (M ^ 7)).charpoly := by
    have h1 : X - C lam ∣ (extMatrix (M ^ 7)).charpoly := Polynomial.dvd_iff_isRoot.mpr hr3
    have h2 : X - C (lam ^ 7) ∣ (extMatrix (M ^ 7)).charpoly := Polynomial.dvd_iff_isRoot.mpr hr1
    have h3 : X - C (lam ^ 49) ∣ (extMatrix (M ^ 7)).charpoly := Polynomial.dvd_iff_isRoot.mpr hr2
    have hcop12 : IsCoprime (X - C lam) (X - C (lam ^ 7)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h12).isUnit
    have hcop123 : IsCoprime ((X - C lam) * (X - C (lam ^ 7))) (X - C (lam ^ 49)) :=
      IsCoprime.mul_left
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h13).isUnit)
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h23).isUnit)
    exact hcop123.mul_dvd (hcop12.mul_dvd h1 h2) h3
  have hchar7 : (extMatrix (M ^ 7)).charpoly = (extMatrix M).charpoly := by
    have hdeg1 : ((X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49))).natDegree = 3 := by
      rw [← hcharM, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg2 : (extMatrix (M ^ 7)).charpoly.natDegree = 3 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmon1 : ((X - C lam) * (X - C (lam ^ 7)) * (X - C (lam ^ 49))).Monic :=
      ((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)
    have hmon2 : (extMatrix (M ^ 7)).charpoly.Monic := Matrix.charpoly_monic _
    have heq := Polynomial.eq_of_monic_of_associated hmon1 hmon2
      (Polynomial.associated_of_dvd_of_natDegree_le hdvd hmon2.ne_zero (by omega))
    rw [← heq, ← hcharM]
  rw [extMatrix_charpoly, extMatrix_charpoly] at hchar7
  rw [mem_classSet_iff, Polynomial.map_injective _
    (algebraMap (ZMod 7) (GaloisField 7 3)).injective hchar7, ← mem_classSet_iff]
  exact hM

private lemma pow_343_eq_self_of_mem {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) : M ^ 343 = M := by
  have h57 := pow_57_eq_one_of_hasNoEigenvalue (hasNoEigenvalue_of_mem_classSet hp hM)
  rw [show (343 : ℕ) = 57 * 6 + 1 from rfl, pow_add, pow_mul, pow_one, h57, one_pow, one_mul]

/-- On all `18` classes `validPairs`, `M ↦ M ^ 7` maps `classSet p.1 p.2` bijectively onto
itself (with inverse `M ↦ M ^ 49 = M ^ (7 ^ 2)`). -/
theorem pow_7_bijOn_validPairs {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 7) (classSet p.1 p.2) (classSet p.1 p.2) := by
  have hinv_id (M : SL(3, ZMod 7)) (hM : M ∈ classSet p.1 p.2) : (M ^ 7) ^ 49 = M := by
    rw [← pow_mul]; exact pow_343_eq_self_of_mem hp hM
  refine ⟨fun M hM ↦ pow_7_mem_same_classSet hp hM, fun M₁ hM₁ M₂ hM₂ heq ↦ ?_, fun N hN ↦ ?_⟩
  · dsimp only at heq
    rw [← hinv_id M₁ hM₁, heq, hinv_id M₂ hM₂]
  · refine ⟨N ^ 49, ?_, ?_⟩
    · have h7 (X : SL(3, ZMod 7)) (hX : X ∈ classSet p.1 p.2) := pow_7_mem_same_classSet hp hX
      simpa only [← pow_mul] using h7 (N ^ 7) (h7 N hN)
    · dsimp only
      rw [← pow_mul, mul_comm 49 7, pow_mul]
      exact hinv_id N hN

/-- On all `18` classes `validPairs`, `M ↦ M ^ 49` (`= M ^ (7 ^ 2)`) maps `classSet p.1 p.2`
bijectively onto itself, inverting `M ↦ M ^ 7`. -/
theorem pow_49_bijOn_validPairs {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ 49) (classSet p.1 p.2) (classSet p.1 p.2) := by
  have h7 (X : SL(3, ZMod 7)) (hX : X ∈ classSet p.1 p.2) := pow_7_mem_same_classSet hp hX
  have h49 (X : SL(3, ZMod 7)) (hX : X ∈ classSet p.1 p.2) : X ^ 49 ∈ classSet p.1 p.2 := by
    simpa only [← pow_mul] using h7 (X ^ 7) (h7 X hX)
  have hinv_id (M : SL(3, ZMod 7)) (hM : M ∈ classSet p.1 p.2) : (M ^ 49) ^ 7 = M := by
    rw [← pow_mul]; exact pow_343_eq_self_of_mem hp hM
  refine ⟨h49, fun M₁ hM₁ M₂ hM₂ heq ↦ ?_, fun N hN ↦ ?_⟩
  · dsimp only at heq
    rw [← hinv_id M₁ hM₁, heq, hinv_id M₂ hM₂]
  · refine ⟨N ^ 7, h7 N hN, ?_⟩
    dsimp only
    rw [← pow_mul, mul_comm 7 49, pow_mul]
    exact hinv_id N hN

/-- For every pair `p : ZMod 7 × ZMod 7` (and in particular on all `18` classes `validPairs`),
inversion `M ↦ M⁻¹` maps `classSet p.1 p.2` bijectively onto `classSet p.2 p.1`. -/
theorem inv_bijOn_validPairs (p : ZMod 7 × ZMod 7) :
    Set.BijOn (fun M : SL(3, ZMod 7) ↦ M⁻¹) (classSet p.1 p.2) (classSet p.2 p.1) :=
  ⟨fun _ hM ↦ inv_mem_classSet_iff.mpr hM, fun _ _ _ _ heq ↦ inv_injective heq,
   fun N hN ↦ ⟨N⁻¹, inv_mem_classSet_iff.mpr (by simpa using hN), inv_inv N⟩⟩

/-- All Section 4.1 power-map bijections (`1 ≤ k ≤ 18`) on `order19Pairs` preserve element
orders. -/
theorem pow_orderOf_eq_of_mem_order19Pairs {p : ZMod 7 × ZMod 7} (hp : p ∈ order19Pairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) {k : ℕ} (hk1 : 1 ≤ k) (hk18 : k ≤ 18) :
    orderOf (M ^ k) = orderOf M ∧ orderOf (M ^ k) = 19 := by
  have h19 : orderOf M = 19 := orderOf_eq_19_on_order19Pairs hp hM
  have hcop : Nat.Coprime k 19 :=
    ((Fact.out : Nat.Prime 19).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  have hkord : orderOf (M ^ k) = 19 := orderOf_pow_eq_of_coprime h19 hcop
  exact ⟨hkord.trans h19.symm, hkord⟩

/-- Raising to the `7`-th or `49`-th power (and inverting) preserves element orders across all
`18` eigenvalue-less classes `validPairs`. -/
theorem pow_7_and_49_orderOf_eq_of_mem_validPairs {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs)
    {M : SL(3, ZMod 7)} (hM : M ∈ classSet p.1 p.2) :
    orderOf (M ^ 7) = orderOf M ∧ orderOf (M ^ 49) = orderOf M ∧
      orderOf M⁻¹ = orderOf M := by
  have hno := hasNoEigenvalue_of_mem_classSet hp hM
  rcases orderOf_eq_19_or_57_of_noEigen hno with h19 | h57
  · exact ⟨(orderOf_pow_eq_of_coprime h19 (by decide)).trans h19.symm,
      (orderOf_pow_eq_of_coprime h19 (by decide)).trans h19.symm, orderOf_inv M⟩
  · exact ⟨(orderOf_pow_eq_of_coprime h57 (by decide)).trans h57.symm,
      (orderOf_pow_eq_of_coprime h57 (by decide)).trans h57.symm, orderOf_inv M⟩

/-! ### Centralizers, repaired commuting dichotomy, and simultaneous conjugacy -/

private lemma conj_comm_iff_grp {G : Type*} [Group G] (g R X : G) :
    X * (g * R * g⁻¹) = (g * R * g⁻¹) * X ↔ (g⁻¹ * X * g) * R = R * (g⁻¹ * X * g) := by
  constructor <;> intro h
  · calc g⁻¹ * X * g * R = g⁻¹ * (X * (g * R * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * R * g⁻¹) * X) * g := by rw [h]
      _ = R * (g⁻¹ * X * g) := by group
  · calc X * (g * R * g⁻¹) = g * ((g⁻¹ * X * g) * R) * g⁻¹ := by group
      _ = g * (R * (g⁻¹ * X * g)) * g⁻¹ := by rw [h]
      _ = (g * R * g⁻¹) * X := by group

private lemma conj_eq_of_zpow_grp {G : Type*} [Group G] (g A B X : G) (k : ℤ)
    (h : g⁻¹ * X * g = A ^ k) (hB : B = g * A * g⁻¹) : X = B ^ k := by
  rw [hB, conj_zpow, ← h]
  group

private lemma conj_comm_zpow_grp {G : Type*} [Group G] (g A R : G) (k : ℤ)
    (h : A ^ k * R = R * A ^ k) :
    (g * A * g⁻¹) ^ k * (g * R * g⁻¹) = (g * R * g⁻¹) * (g * A * g⁻¹) ^ k := by
  rw [conj_zpow]
  calc (g * A ^ k * g⁻¹) * (g * R * g⁻¹) = g * (A ^ k * R) * g⁻¹ := by group
    _ = g * (R * A ^ k) * g⁻¹ := by rw [h]
    _ = (g * R * g⁻¹) * (g * A ^ k * g⁻¹) := by group

private lemma centralizer_repOfPair_eq_zpowers_matM1 {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    Subgroup.centralizer ({repOfPair p} : Set SL(3, ZMod 7)) = Subgroup.zpowers matM1 := by
  obtain ⟨k, hk⟩ := exists_pow_matM1_eq_repOfPair hp
  have hle : Subgroup.zpowers matM1 ≤
      Subgroup.centralizer ({repOfPair p} : Set SL(3, ZMod 7)) := by
    rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff, ← hk]
    exact ((Commute.refl matM1).pow_right k).eq
  have hcard1 : Nat.card (Subgroup.zpowers matM1) = 57 := by
    rw [Nat.card_zpowers, orderOf_matM1]
  have hcard2 : Nat.card (Subgroup.centralizer ({repOfPair p} : Set SL(3, ZMod 7))) = 57 :=
    (ncard_conjClass_and_centralizer_of_hasNoEigenvalue
      (hasNoEigenvalue_of_mem_classSet hp (repOfPair_mem_classSet hp))).2
  exact (Subgroup.eq_of_le_of_card_ge hle (by omega)).symm

/-- Every eigenvalue-less matrix `M ∈ SL(3, ZMod 7)` has a cyclic centralizer generated by an
eigenvalue-less element `G` of order `57` with `G ^ 19` in the center of `SL(3, ZMod 7)`. -/
theorem centralizer_eq_zpowers_of_hasNoEigenvalue {M : SL(3, ZMod 7)} (hM : HasNoEigenvalue M) :
    ∃ G : SL(3, ZMod 7),
      Subgroup.centralizer ({M} : Set SL(3, ZMod 7)) = Subgroup.zpowers G ∧
      HasNoEigenvalue G ∧
      orderOf G = 57 ∧
      G ^ 19 ∈ Subgroup.center SL(3, ZMod 7) := by
  obtain ⟨p, hp, hMp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp hM
  rw [classSet_eq_conjClass_carrier_of_mem_validPairs hp,
    ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hMp
  rcases isConj_iff.mp hMp.symm with ⟨g, hg⟩
  let G : SL(3, ZMod 7) := g * matM1 * g⁻¹
  have hconjG : IsConj matM1 G := isConj_iff.mpr ⟨g, rfl⟩
  refine ⟨G, ?_, (hasNoEigenvalue_iff_of_isConj hconjG).mp matM1_hasNoEigenvalue,
    (orderOf_eq_of_isConj hconjG).symm.trans orderOf_matM1, ?_⟩
  · ext X
    simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_zpowers_iff]
    constructor
    · intro hX
      rw [← hg, commute_iff_eq, conj_comm_iff_grp] at hX
      have hmem : g⁻¹ * X * g ∈ Subgroup.zpowers matM1 := by
        rw [← centralizer_repOfPair_eq_zpowers_matM1 hp, Subgroup.mem_centralizer_singleton_iff,
          commute_iff_eq]
        exact hX
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
      exact ⟨k, (conj_eq_of_zpow_grp g matM1 G X k hk.symm rfl).symm⟩
    · rintro ⟨k, rfl⟩
      have hzpow : matM1 ^ k ∈ Subgroup.centralizer ({repOfPair p} : Set SL(3, ZMod 7)) := by
        rw [centralizer_repOfPair_eq_zpowers_matM1 hp]
        exact Subgroup.zpow_mem_zpowers matM1 k
      rw [← hg, commute_iff_eq]
      exact conj_comm_zpow_grp g matM1 (repOfPair p) k
        (Subgroup.mem_centralizer_singleton_iff.mp hzpow).eq
  · rw [show G ^ 19 = g * matM1 ^ 19 * g⁻¹ from conj_pow, matM1_pow_19]
    have hcomm := commute_scalarFour g
    rw [show g * scalarFour * g⁻¹ = scalarFour by rw [← hcomm.eq]; simp [mul_assoc]]
    exact scalarFour_mem_center

/-- Repaired commuting dichotomy excluding the full center `{1, 2I, 4I}` of `SL(3, ZMod 7)`:
a commuting set avoiding the center either consists entirely of matrices with eigenvalues, or
consists entirely of eigenvalue-less powers of a single matrix `M`. -/
theorem commuting_dichotomy_excluding_center {S : Set SL(3, ZMod 7)}
    (hcomm : ∀ A ∈ S, ∀ B ∈ S, Commute A B)
    (hnc : ∀ A ∈ S, A ∉ Subgroup.center SL(3, ZMod 7)) :
    (∀ A ∈ S, ¬ HasNoEigenvalue A) ∨
      (∃ M : SL(3, ZMod 7), HasNoEigenvalue M ∧
        ∀ A ∈ S, HasNoEigenvalue A ∧ ∃ k : ℕ, A = M ^ k) := by
  by_cases h : ∀ A ∈ S, ¬ HasNoEigenvalue A
  · exact Or.inl h
  · push Not at h
    rcases h with ⟨M₀, hM₀S, hM₀no⟩
    obtain ⟨G, hcent, hGno, hGord, hG19⟩ := centralizer_eq_zpowers_of_hasNoEigenvalue hM₀no
    refine Or.inr ⟨G, hGno, fun A hAS ↦ ?_⟩
    have hAmem : A ∈ Subgroup.zpowers G := by
      rw [← hcent, Subgroup.mem_centralizer_singleton_iff]
      exact (hcomm A hAS M₀ hM₀S).eq
    rcases Subgroup.mem_zpowers_iff.mp hAmem with ⟨m, hm⟩
    let k : ℕ := (m % (57 : ℤ)).toNat
    have hk_nonneg : 0 ≤ m % (57 : ℤ) := Int.emod_nonneg m (by decide)
    have hk_lt : k < 57 := by
      have hlt := Int.emod_lt_of_pos m (by decide : (0 : ℤ) < 57)
      omega
    have hAeq : A = G ^ k := by
      rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg hk_nonneg,
        show (m % (57 : ℤ)) = m % (orderOf G : ℤ) by rw [hGord]; rfl, zpow_mod_orderOf]
    have hk_not_dvd : ¬ 19 ∣ k := by
      rintro ⟨q, hq⟩
      apply hnc A hAS
      rw [hAeq, hq, pow_mul]
      exact Subgroup.pow_mem _ hG19 q
    have hordA : orderOf A = 19 ∨ orderOf A = 57 := by
      rw [hAeq, orderOf_pow' G (by intro hk0; rw [hk0] at hk_not_dvd; exact hk_not_dvd ⟨0, rfl⟩),
        hGord]
      have hfin : ∀ r : Fin 57, ¬ 19 ∣ r.1 →
          57 / Nat.gcd 57 r.1 = 19 ∨ 57 / Nat.gcd 57 r.1 = 57 := by decide
      exact hfin ⟨k, hk_lt⟩ hk_not_dvd
    exact ⟨(orderOf_eq_19_or_57_iff_hasNoEigenvalue A).mp hordA, k, hAeq⟩

/-- Repaired simultaneous conjugacy characterization: for any commuting tuple
`A : Fin n → SL(3, ZMod 7)` of eigenvalue-less matrices and any tuple `B : Fin n → SL(3, ZMod 7)`,
`A` and `B` are simultaneously conjugate iff there exist conjugate `M₁, M₂` and exponents `k` with
`A i = M₁ ^ k i` and `B i = M₂ ^ k i`. -/
theorem simultaneous_conjugacy_iff_rep {n : ℕ} (A B : Fin n → SL(3, ZMod 7))
    (hcommA : ∀ i j, Commute (A i) (A j)) (hnoA : ∀ i, HasNoEigenvalue (A i)) :
    (∃ g : SL(3, ZMod 7), ∀ i, g * A i * g⁻¹ = B i) ↔
      ∃ M₁ M₂ : SL(3, ZMod 7), IsConj M₁ M₂ ∧
        ∃ k : Fin n → ℕ, ∀ i, A i = M₁ ^ k i ∧ B i = M₂ ^ k i := by
  constructor
  · rintro ⟨g, hg⟩
    by_cases hn : n = 0
    · subst hn
      exact ⟨matM1, matM1, IsConj.refl matM1, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    · let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      obtain ⟨M₁, hcent, _, _, _⟩ := centralizer_eq_zpowers_of_hasNoEigenvalue (hnoA i0)
      have hpow : ∀ i : Fin n, ∃ k : ℕ, A i = M₁ ^ k := fun i ↦ by
        have hmem : A i ∈ Subgroup.zpowers M₁ := by
          rw [← hcent, Subgroup.mem_centralizer_singleton_iff]
          exact (hcommA i i0).eq
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
        let r : ℕ := (m % (orderOf M₁ : ℤ)).toNat
        have hr_nonneg : 0 ≤ m % (orderOf M₁ : ℤ) :=
          Int.emod_nonneg m (Int.natCast_ne_zero.mpr (orderOf_pos M₁).ne')
        refine ⟨r, ?_⟩
        rw [← hm, ← zpow_natCast, Int.toNat_of_nonneg hr_nonneg, zpow_mod_orderOf]
      choose k hk using hpow
      refine ⟨M₁, g * M₁ * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, k, fun i ↦ ⟨hk i, ?_⟩⟩
      rw [← hg i, hk i, conj_pow]
  · rintro ⟨M₁, M₂, hconj, k, hk⟩
    rcases isConj_iff.mp hconj with ⟨g, rfl⟩
    refine ⟨g, fun i ↦ ?_⟩
    rw [(hk i).1, (hk i).2, conj_pow]

/-- Explicit conjugator and modular-exponent form of simultaneous conjugacy for commuting
eigenvalue-less tuples. -/
theorem simultaneous_conjugacy_of_mod_orderOf {n : ℕ} (A B : Fin n → SL(3, ZMod 7))
    {g M₁ M₂ : SL(3, ZMod 7)} (hg : g * M₁ * g⁻¹ = M₂)
    {k₁ k₂ : Fin n → ℕ}
    (hmod : ∀ i, k₁ i % orderOf M₁ = k₂ i % orderOf M₁)
    (hA : ∀ i, A i = M₁ ^ k₁ i) (hB : ∀ i, B i = M₂ ^ k₂ i) :
    orderOf M₁ = orderOf M₂ ∧ ∀ i, g * A i * g⁻¹ = B i := by
  have hord : orderOf M₁ = orderOf M₂ := orderOf_eq_of_isConj (isConj_iff.mpr ⟨g, hg⟩)
  refine ⟨hord, fun i ↦ ?_⟩
  calc g * A i * g⁻¹ = g * M₁ ^ k₁ i * g⁻¹ := by rw [hA i]
    _ = (g * M₁ * g⁻¹) ^ k₁ i := conj_pow.symm
    _ = M₂ ^ k₁ i := by rw [hg]
    _ = M₂ ^ (k₁ i % orderOf M₂) := (pow_mod_orderOf M₂ (k₁ i)).symm
    _ = M₂ ^ (k₂ i % orderOf M₂) := by rw [← hord, hmod i]
    _ = M₂ ^ k₂ i := pow_mod_orderOf M₂ (k₂ i)
    _ = B i := (hB i).symm

/-! ### Section 6 consequences for `PSL(3, ZMod 7)` -/

/-- The canonical quotient homomorphism `SL(3, ZMod 7) →* PSL(3, ZMod 7)`. -/
def toPSL : SL(3, ZMod 7) →* PSL(3, ZMod 7) :=
  QuotientGroup.mk' (Subgroup.center SL(3, ZMod 7))

lemma toPSL_def : toPSL = QuotientGroup.mk' (Subgroup.center SL(3, ZMod 7)) := by rfl

@[simp]
lemma toPSL_scalarTwo : toPSL scalarTwo = 1 :=
  (QuotientGroup.eq_one_iff _).mpr scalarTwo_mem_center

@[simp]
lemma toPSL_scalarFour : toPSL scalarFour = 1 :=
  (QuotientGroup.eq_one_iff _).mpr scalarFour_mem_center

lemma toPSL_surjective : Function.Surjective toPSL :=
  QuotientGroup.mk'_surjective _

/-- Image of `classSet i j` in `PSL(3, ZMod 7)`. -/
def pslClass (i j : ZMod 7) : Set PSL(3, ZMod 7) :=
  toPSL '' classSet i j

lemma pslClass_def (i j : ZMod 7) : pslClass i j = toPSL '' classSet i j := by rfl

private lemma toPSL_eq_one_iff (M : SL(3, ZMod 7)) :
    toPSL M = 1 ↔ M ∈ Subgroup.center SL(3, ZMod 7) :=
  QuotientGroup.eq_one_iff M

/-- Scaling by `scalarTwo` collapses `[2i, 4j]` onto the same image as `[i, j]` in
`PSL(3, ZMod 7)`. -/
theorem pslClass_scaleTwo (i j : ZMod 7) :
    toPSL '' classSet (2 * i) (4 * j) = pslClass i j := by
  ext x
  simp only [pslClass_def, Set.mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨scalarFour * M, ?_, by rw [map_mul, toPSL_scalarFour, one_mul]⟩
    simpa only [scaleTwoEquivClassSet_symm_apply] using
      ((scaleTwoEquivClassSet i j).symm ⟨M, hM⟩).2
  · rintro ⟨M, hM, rfl⟩
    refine ⟨scalarTwo * M, scalarTwo_mul_mem_classSet_iff.mpr hM, ?_⟩
    rw [map_mul, toPSL_scalarTwo, one_mul]

/-- Scaling by `scalarFour` collapses `[4i, 2j]` onto the same image as `[i, j]` in
`PSL(3, ZMod 7)`. -/
theorem pslClass_scaleFour (i j : ZMod 7) :
    toPSL '' classSet (4 * i) (2 * j) = pslClass i j := by
  ext x
  simp only [pslClass_def, Set.mem_image]
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨scalarTwo * M, ?_, by rw [map_mul, toPSL_scalarTwo, one_mul]⟩
    have h := scalarTwo_mul_mem_classSet_iff.mpr hM
    have hi : (2 : ZMod 7) * (4 * i) = i := by
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination i * h7
    have hj : (4 : ZMod 7) * (2 * j) = j := by
      have h7 : (7 : ZMod 7) = 0 := by decide
      linear_combination j * h7
    rwa [hi, hj] at h
  · rintro ⟨M, hM, rfl⟩
    refine ⟨scalarFour * M, scalarFour_mul_mem_classSet_iff.mpr hM, ?_⟩
    rw [map_mul, toPSL_scalarFour, one_mul]

private lemma image_conjClass_toPSL (M : SL(3, ZMod 7)) :
    toPSL '' (ConjClasses.mk M).carrier = (ConjClasses.mk (toPSL M)).carrier := by
  ext y
  simp only [Set.mem_image, ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  constructor
  · rintro ⟨N, hN, rfl⟩
    rcases isConj_iff.mp hN.symm with ⟨g, rfl⟩
    refine (isConj_iff.mpr ⟨toPSL g, ?_⟩).symm
    simp only [map_mul, map_inv]
  · intro hy
    rcases isConj_iff.mp hy.symm with ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := toPSL_surjective h
    refine ⟨g * M * g⁻¹, (isConj_iff.mpr ⟨g, rfl⟩).symm, ?_⟩
    simp only [map_mul, map_inv]

/-- For every `p ∈ validPairs`, `pslClass p.1 p.2` is the conjugacy class of
`toPSL (repOfPair p)` in `PSL(3, ZMod 7)`. -/
theorem pslClass_eq_conjClass_carrier {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    pslClass p.1 p.2 = (ConjClasses.mk (toPSL (repOfPair p))).carrier := by
  rw [pslClass_def, classSet_eq_conjClass_carrier_of_mem_validPairs hp, image_conjClass_toPSL]

private lemma injOn_toPSL_classSet {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    Set.InjOn toPSL (classSet p.1 p.2) := by
  intro M hM N hN heq
  have hmem : M⁻¹ * N ∈ Subgroup.center SL(3, ZMod 7) :=
    (toPSL_eq_one_iff _).mp (by rw [map_mul, map_inv, heq, inv_mul_cancel])
  have hzero : p ≠ (0, 0) := by
    intro h0; subst h0
    revert hp; rw [validPairs_def]; decide
  have hne2 : (2 * p.1, 4 * p.2) ≠ p := fun heq2 ↦ hzero <| by
    have h1 : 2 * p.1 = p.1 := congrArg Prod.fst heq2
    have h2 : 4 * p.2 = p.2 := congrArg Prod.snd heq2
    have h1z : p.1 = 0 := by linear_combination h1
    have h2z : (3 : ZMod 7) * p.2 = 0 := by linear_combination h2
    exact Prod.ext h1z ((mul_eq_zero.mp h2z).resolve_left (by decide))
  have hne4 : (4 * p.1, 2 * p.2) ≠ p := fun heq4 ↦ hzero <| by
    have h1 : 4 * p.1 = p.1 := congrArg Prod.fst heq4
    have h2 : 2 * p.2 = p.2 := congrArg Prod.snd heq4
    have h1z : (3 : ZMod 7) * p.1 = 0 := by linear_combination h1
    have h2z : p.2 = 0 := by linear_combination h2
    exact Prod.ext ((mul_eq_zero.mp h1z).resolve_left (by decide)) h2z
  rcases mem_center_SL3_iff.mp hmem with h1 | h2 | h4
  · exact inv_mul_eq_one.mp h1
  · have hN2 : N = scalarTwo * M := by
      have hm := congrArg (M * ·) h2
      simpa [mul_assoc, (commute_scalarTwo M).eq] using hm
    rw [hN2] at hN
    exact absurd hN (Set.disjoint_left.mp (classSet_disjoint hne2)
      (scalarTwo_mul_mem_classSet_iff.mpr hM))
  · have hN4 : N = scalarFour * M := by
      have hm := congrArg (M * ·) h4
      simpa [mul_assoc, (commute_scalarFour M).eq] using hm
    rw [hN4] at hN
    exact absurd hN (Set.disjoint_left.mp (classSet_disjoint hne4)
      (scalarFour_mul_mem_classSet_iff.mpr hM))

/-- Each `pslClass p.1 p.2` (`p ∈ validPairs`) has cardinality `2 ^ 5 * 3 ^ 2 * 7 ^ 3`. -/
theorem ncard_pslClass_eq {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs) :
    (pslClass p.1 p.2).ncard = 2 ^ 5 * 3 ^ 2 * 7 ^ 3 := by
  rw [pslClass_def, Set.InjOn.ncard_image (injOn_toPSL_classSet hp),
    ncard_classSet_eq_of_mem_validPairs_val hp]

/-- Every element in `pslClass p.1 p.2` (`p ∈ validPairs`) has order `19` in `PSL(3, ZMod 7)`. -/
theorem orderOf_eq_19_of_mem_pslClass {p : ZMod 7 × ZMod 7} (hp : p ∈ validPairs)
    {x : PSL(3, ZMod 7)} (hx : x ∈ pslClass p.1 p.2) : orderOf x = 19 := by
  rcases hx with ⟨M, hM, rfl⟩
  have hno := hasNoEigenvalue_of_mem_classSet hp hM
  have h19 : (toPSL M) ^ 19 = 1 := by
    rw [← map_pow, toPSL_eq_one_iff]
    rcases orderOf_eq_19_or_57_of_noEigen hno with ho19 | ho57
    · rw [← ho19, pow_orderOf_eq_one]; exact Subgroup.one_mem _
    · obtain ⟨q, hq, hMq⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs M).mp hno
      rw [classSet_eq_conjClass_carrier_of_mem_validPairs hq,
        ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hMq
      rcases isConj_iff.mp hMq.symm with ⟨g, rfl⟩
      rw [conj_pow]
      have hc : (repOfPair q) ^ 19 ∈ Subgroup.center SL(3, ZMod 7) := by
        obtain ⟨k, hk⟩ := exists_pow_matM1_eq_repOfPair hq
        rw [← hk, ← pow_mul, mul_comm k 19, pow_mul, matM1_pow_19]
        exact Subgroup.pow_mem _ scalarFour_mem_center k
      rcases mem_center_SL3_iff.mp hc with hz | hz | hz
      · rw [hz, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
      · rw [hz, ← (commute_scalarTwo g).eq, mul_assoc, mul_inv_cancel, mul_one]
        exact scalarTwo_mem_center
      · rw [hz, ← (commute_scalarFour g).eq, mul_assoc, mul_inv_cancel, mul_one]
        exact scalarFour_mem_center
  refine orderOf_eq_prime h19 fun h1 ↦ ?_
  have hmem : M ∈ Subgroup.center SL(3, ZMod 7) := (toPSL_eq_one_iff M).mp h1
  have hord_c : orderOf M = 1 ∨ orderOf M = 3 := by
    rcases mem_center_SL3_iff.mp hmem with rfl | rfl | rfl
    · exact Or.inl orderOf_one
    · exact Or.inr orderOf_scalarTwo
    · exact Or.inr orderOf_scalarFour
  rcases orderOf_ne_one_and_ne_three_of_hasNoEigenvalue hno with ⟨hne1, hne3⟩
  rcases hord_c with ho1 | ho3
  · exact hne1 ho1
  · exact hne3 ho3

/-- Distinct pairs in `order19Pairs` give disjoint conjugacy classes in `PSL(3, ZMod 7)`. -/
theorem pslClass_disjoint {i₁ j₁ i₂ j₂ : ZMod 7}
    (h1 : (i₁, j₁) ∈ order19Pairs) (h2 : (i₂, j₂) ∈ order19Pairs)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) : Disjoint (pslClass i₁ j₁) (pslClass i₂ j₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨M, hM, rfl⟩ ⟨N, hN, hNM⟩
  have hmem : M⁻¹ * N ∈ Subgroup.center SL(3, ZMod 7) :=
    (toPSL_eq_one_iff _).mp (by rw [map_mul, map_inv, hNM, inv_mul_cancel])
  have hordM : orderOf M = 19 := orderOf_eq_19_on_order19Pairs h1 hM
  have hordN : orderOf N = 19 := orderOf_eq_19_on_order19Pairs h2 hN
  rcases mem_center_SL3_iff.mp hmem with h1c | h2c | h4c
  · have hMN : M = N := inv_mul_eq_one.mp h1c
    subst hMN
    exact Set.disjoint_left.mp (classSet_disjoint hne) hM hN
  · have hN2 : N = scalarTwo * M := by
      have hm := congrArg (M * ·) h2c
      simpa [mul_assoc, (commute_scalarTwo M).eq] using hm
    have h57 : orderOf N = 57 := hN2 ▸ orderOf_scalarTwo_mul_eq_57 hordM
    omega
  · have hN4 : N = scalarFour * M := by
      have hm := congrArg (M * ·) h4c
      simpa [mul_assoc, (commute_scalarFour M).eq] using hm
    have h57 : orderOf N = 57 := hN4 ▸ orderOf_scalarFour_mul_eq_57 hordM
    omega

/-- There are exactly `6` conjugacy classes of order-`19` elements in `PSL(3, ZMod 7)`. -/
theorem ncard_pslNoEigen_conjClasses_eq :
    ({ K : ConjClasses PSL(3, ZMod 7) | ∀ x ∈ K.carrier, orderOf x = 19 }).ncard = 6 := by
  let f : ZMod 7 × ZMod 7 → ConjClasses PSL(3, ZMod 7) :=
    fun p ↦ ConjClasses.mk (toPSL (repOfPair p))
  have heq : { K : ConjClasses PSL(3, ZMod 7) | ∀ x ∈ K.carrier, orderOf x = 19 } =
      f '' (order19Pairs : Set (ZMod 7 × ZMod 7)) := by
    ext K
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hK
      obtain ⟨x, hxK⟩ := K.exists_rep
      have hx19 : orderOf x = 19 := hK x (ConjClasses.mem_carrier_iff_mk_eq.mpr hxK)
      obtain ⟨M, rfl⟩ := toPSL_surjective x
      have hM19 : M ^ 19 ∈ Subgroup.center SL(3, ZMod 7) :=
        (toPSL_eq_one_iff _).mp (by rw [map_pow, ← hx19, pow_orderOf_eq_one])
      have hM57 : M ^ 57 = 1 := by
        rw [show (57 : ℕ) = 19 * 3 from rfl, pow_mul]
        rcases mem_center_SL3_iff.mp hM19 with h1 | h2 | h4
        · simp [h1]
        · simp [h2, scalarTwo_pow_three]
        · simp [h4, scalarFour_pow_three]
      have h19_dvd : 19 ∣ orderOf M := by
        rw [← hx19]
        exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, pow_orderOf_eq_one, map_one])
      have h57_dvd : orderOf M ∣ 57 := orderOf_dvd_of_pow_eq_one hM57
      have hord_cases : orderOf M = 19 ∨ orderOf M = 57 := by
        have hfin : ∀ d : Fin 58, 19 ∣ d.1 → d.1 ∣ 57 → d.1 = 19 ∨ d.1 = 57 := by decide
        exact hfin ⟨orderOf M, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h57_dvd)⟩
          h19_dvd h57_dvd
      have exists19 : ∃ N : SL(3, ZMod 7), orderOf N = 19 ∧ toPSL N = toPSL M := by
        rcases hord_cases with ho19 | ho57
        · exact ⟨M, ho19, rfl⟩
        · have hM19_ne1 : M ^ 19 ≠ 1 := by
            intro h1
            have hd := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one h1)
            omega
          rcases mem_center_SL3_iff.mp hM19 with h1 | h2 | h4
          · exact absurd h1 hM19_ne1
          · refine ⟨scalarFour * M, orderOf_eq_prime ?_ ?_, ?_⟩
            · rw [scalarFour_mul_pow, scalarFour_pow_nineteen, h2, scalarFour_mul_scalarTwo]
            · intro h1
              have hM2 : M = scalarTwo := by
                have hm := congrArg (scalarTwo * ·) h1
                simpa [← mul_assoc] using hm
              rw [hM2, orderOf_scalarTwo] at ho57
              omega
            · rw [map_mul, toPSL_scalarFour, one_mul]
          · refine ⟨scalarTwo * M, orderOf_eq_prime ?_ ?_, ?_⟩
            · rw [scalarTwo_mul_pow, scalarTwo_pow_nineteen, h4, scalarTwo_mul_scalarFour]
            · intro h1
              have hM4 : M = scalarFour := by
                have hm := congrArg (scalarFour * ·) h1
                simpa [← mul_assoc] using hm
              rw [hM4, orderOf_scalarFour] at ho57
              omega
            · rw [map_mul, toPSL_scalarTwo, one_mul]
      obtain ⟨N, hN19, hNeq⟩ := exists19
      have hNno := hasNoEigenvalue_of_orderOf_eq_19 hN19
      obtain ⟨p, hpv, hNp⟩ := (hasNoEigenvalue_iff_exists_mem_validPairs N).mp hNno
      have hp19 : p ∈ order19Pairs := by
        rw [← order19Pairs_union_order57Pairs, Finset.mem_union] at hpv
        rcases hpv with hp19 | hp57
        · exact hp19
        · have := orderOf_eq_57_on_order57Pairs hp57 hNp
          omega
      have hconj : toPSL N ∈ (ConjClasses.mk (toPSL (repOfPair p))).carrier := by
        rw [← pslClass_eq_conjClass_carrier hpv]
        exact ⟨N, hNp, rfl⟩
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hconj
      exact ⟨p, hp19, by rw [← hxK, ← hNeq, hconj]⟩
    · rintro ⟨p, hp, rfl⟩ x hx
      rw [← pslClass_eq_conjClass_carrier (order19Pair_valid hp)] at hx
      exact orderOf_eq_19_of_mem_pslClass (order19Pair_valid hp) hx
  have hinj : Set.InjOn f (order19Pairs : Set (ZMod 7 × ZMod 7)) := by
    intro p hp q hq heq
    by_contra hne
    have hmem : toPSL (repOfPair p) ∈ (f q).carrier := by
      rw [← heq]
      exact ConjClasses.mem_carrier_iff_mk_eq.mpr rfl
    rw [← pslClass_eq_conjClass_carrier (order19Pair_valid hq)] at hmem
    have hp_mem : toPSL (repOfPair p) ∈ pslClass p.1 p.2 :=
      ⟨repOfPair p, repOfPair_mem_classSet (order19Pair_valid hp), rfl⟩
    exact Set.disjoint_left.mp (pslClass_disjoint hp hq hne) hp_mem hmem
  rw [heq, Set.InjOn.ncard_image hinj, Set.ncard_coe_finset, card_order19Pairs]

private lemma pslClass_pow_bijOn_of_classSet {p : ZMod 7 × ZMod 7} {q₁ q₂ : ZMod 7}
    (hp : p ∈ order19Pairs) {k : ℕ}
    (hk1 : 1 ≤ k) (hk18 : k ≤ 18)
    (hbij : Set.BijOn (fun M : SL(3, ZMod 7) ↦ M ^ k) (classSet p.1 p.2) (classSet q₁ q₂)) :
    Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass p.1 p.2) (pslClass q₁ q₂) := by
  have hpv := order19Pair_valid hp
  have hcop : Nat.Coprime k 19 := ((Fact.out : Nat.Prime 19).coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact ⟨M ^ k, hbij.mapsTo hM, map_pow toPSL M k⟩
  · intro x hx y hy heq
    dsimp only at heq
    have hpow_id (z : PSL(3, ZMod 7)) (hz : z ∈ pslClass p.1 p.2) : (z ^ k) ^ t = z := by
      rw [← pow_mul, ← pow_mod_orderOf, orderOf_eq_19_of_mem_pslClass hpv hz, ht, pow_one]
    rw [← hpow_id x hx, heq, hpow_id y hy]
  · rintro _ ⟨N, hN, rfl⟩
    obtain ⟨M, hM, hMk⟩ := hbij.surjOn hN
    dsimp only at hMk
    exact ⟨toPSL M, ⟨M, hM, rfl⟩, by dsimp only; rw [← map_pow, hMk]⟩

/-- Section 6 Theorem: power-map permutations on the `6` conjugacy classes in `PSL(3, ZMod 7)`,
where `7` and `11` are inverses on all `6` classes. -/
theorem pslClass_pow_cycles :
    (∀ {k : ℕ}, (k = 2 ∨ k = 3 ∨ k = 14) →
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 4) (pslClass 1 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 1 3) (pslClass 2 0) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 2 0) (pslClass 4 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 4 3) (pslClass 3 1) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 1) (pslClass 0 2) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 0 2) (pslClass 3 4)) ∧
    (∀ {k : ℕ}, (k = 10 ∨ k = 13 ∨ k = 15) →
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 0 2) (pslClass 3 1) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 1) (pslClass 4 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 4 3) (pslClass 2 0) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 2 0) (pslClass 1 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 1 3) (pslClass 3 4) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 4) (pslClass 0 2)) ∧
    (∀ {k : ℕ}, (k = 1 ∨ k = 7 ∨ k = 11) →
      ∀ p ∈ order19Pairs,
        Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass p.1 p.2) (pslClass p.1 p.2)) ∧
    (∀ p ∈ order19Pairs, ∀ x ∈ pslClass p.1 p.2, (x ^ 7) ^ 11 = x ∧ (x ^ 11) ^ 7 = x) ∧
    (∀ {k : ℕ}, (k = 4 ∨ k = 6 ∨ k = 9) →
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 4) (pslClass 2 0) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 2 0) (pslClass 3 1) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 1) (pslClass 3 4) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 1 3) (pslClass 4 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 4 3) (pslClass 0 2) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 0 2) (pslClass 1 3)) ∧
    (∀ {k : ℕ}, (k = 5 ∨ k = 16 ∨ k = 17) →
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 1) (pslClass 2 0) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 2 0) (pslClass 3 4) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 4) (pslClass 3 1) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 0 2) (pslClass 4 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 4 3) (pslClass 1 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 1 3) (pslClass 0 2)) ∧
    (∀ {k : ℕ}, (k = 8 ∨ k = 12 ∨ k = 18) →
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 4) (pslClass 4 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 4 3) (pslClass 3 4) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 1 3) (pslClass 3 1) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 3 1) (pslClass 1 3) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 2 0) (pslClass 0 2) ∧
      Set.BijOn (fun x : PSL(3, ZMod 7) ↦ x ^ k) (pslClass 0 2) (pslClass 2 0)) := by
  have hmem (a b : ZMod 7) (h : (a, b) ∈ order19Pairs := by rw [order19Pairs_def]; decide) :
      (a, b) ∈ order19Pairs := h
  refine ⟨fun {k} hk ↦ ?_, fun {k} hk ↦ ?_, fun {k} hk p hp ↦ ?_, fun p hp x hx ↦ ?_,
    fun {k} hk ↦ ?_, fun {k} hk ↦ ?_, fun {k} hk ↦ ?_⟩
  · have h := pow_bijOn_sixCycle_fwd hk
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨pslClass_pow_bijOn_of_classSet (hmem 3 4) hk1 hk18 h.1,
      pslClass_pow_bijOn_of_classSet (hmem 1 3) hk1 hk18 h.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 2 0) hk1 hk18 h.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 4 3) hk1 hk18 h.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 1) hk1 hk18 h.2.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 0 2) hk1 hk18 h.2.2.2.2.2⟩
  · have h := pow_bijOn_sixCycle_rev hk
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨pslClass_pow_bijOn_of_classSet (hmem 0 2) hk1 hk18 h.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 1) hk1 hk18 h.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 4 3) hk1 hk18 h.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 2 0) hk1 hk18 h.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 1 3) hk1 hk18 h.2.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 4) hk1 hk18 h.2.2.2.2.2⟩
  · exact pslClass_pow_bijOn_of_classSet hp
      (by rcases hk with rfl | rfl | rfl <;> decide)
      (by rcases hk with rfl | rfl | rfl <;> decide) ((pow_bijOn_order19_id hk).1 p hp)
  · have h19 := orderOf_eq_19_of_mem_pslClass (order19Pair_valid hp) hx
    exact ⟨by rw [← pow_mul, ← pow_mod_orderOf, h19, show 7 * 11 % 19 = 1 by decide, pow_one],
      by rw [← pow_mul, ← pow_mod_orderOf, h19, show 11 * 7 % 19 = 1 by decide, pow_one]⟩
  · have h := pow_bijOn_threeCycles_fwd hk
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨pslClass_pow_bijOn_of_classSet (hmem 3 4) hk1 hk18 h.1,
      pslClass_pow_bijOn_of_classSet (hmem 2 0) hk1 hk18 h.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 1) hk1 hk18 h.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 1 3) hk1 hk18 h.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 4 3) hk1 hk18 h.2.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 0 2) hk1 hk18 h.2.2.2.2.2⟩
  · have h := pow_bijOn_threeCycles_rev hk
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨pslClass_pow_bijOn_of_classSet (hmem 3 1) hk1 hk18 h.1,
      pslClass_pow_bijOn_of_classSet (hmem 2 0) hk1 hk18 h.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 4) hk1 hk18 h.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 0 2) hk1 hk18 h.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 4 3) hk1 hk18 h.2.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 1 3) hk1 hk18 h.2.2.2.2.2⟩
  · have h := (pow_bijOn_twoCycles hk).1
    have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> decide
    have hk18 : k ≤ 18 := by rcases hk with rfl | rfl | rfl <;> decide
    exact ⟨pslClass_pow_bijOn_of_classSet (hmem 3 4) hk1 hk18 h.1,
      pslClass_pow_bijOn_of_classSet (hmem 4 3) hk1 hk18 h.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 1 3) hk1 hk18 h.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 3 1) hk1 hk18 h.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 2 0) hk1 hk18 h.2.2.2.2.1,
      pslClass_pow_bijOn_of_classSet (hmem 0 2) hk1 hk18 h.2.2.2.2.2⟩

end Papers.arxiv_2303_14393
