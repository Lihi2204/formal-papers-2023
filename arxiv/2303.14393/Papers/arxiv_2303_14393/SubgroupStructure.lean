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

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.Atoms
public import Papers.arxiv_2303_14393.Defs
public import Papers.arxiv_2303_14393.MaximalSubgroup

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Papers.arxiv_2303_14393.ConjugacyClassification
import Papers.arxiv_2303_14393.ConjugacyPrelims
import Papers.arxiv_2303_14393.GroupSizes

/-!
# Subgroup Structure of `SL(3, ZMod 7)`

This module formalizes the absence of elements of orders `9` and `27` in `SL(3, ZMod 7)`, the
normalizer order `3 ^ 2 * 19` of a Sylow `19`-subgroup (together with the containment of the
center), the repaired subgroup-size table lemma for subgroups containing a Sylow `19`-subgroup,
and the trivial intersection of order-`19` subgroups with conjugates of `blockUpperTriangular`
(yielding a maximal subgroup not conjugate to `blockUpperTriangular`) from Section 5 of
arXiv:2303.14393v1, all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2303.14393».no_element_of_order_nine` and
  `Papers.«arxiv-2303.14393».no_element_of_order_twenty_seven`: `SL(3, ZMod 7)` contains no
  elements of order `9` or `27`.
- `Papers.«arxiv-2303.14393».natCard_normalizer_sylow19`,
  `Papers.«arxiv-2303.14393».center_le_normalizer_sylow19`, and
  `Papers.«arxiv-2303.14393».sup_center_le_normalizer_sylow19`: the normalizer of a Sylow
  `19`-subgroup has cardinality `3 ^ 2 * 19` and contains `P ⊔ Subgroup.center SL(3, ZMod 7)` of
  cardinality `3 * 19`.
- `Papers.«arxiv-2303.14393».natCard_normalizer_in_subgroup_sylow19`,
  `Papers.«arxiv-2303.14393».subgroupSizeRow1`, `subgroupSizeRow2`, `subgroupSizeRow3`,
  `subgroupSizeTable`, and `Papers.«arxiv-2303.14393».natCard_subgroup_mem_table_of_sylow19_le`:
  the repaired 15-entry table of candidate cardinalities for subgroups `H ≥ P`.
- `Papers.«arxiv-2303.14393».inf_conj_blockUpperTriangular_eq_bot_of_natCard_eq_19` and
  `Papers.«arxiv-2303.14393».exists_isCoatom_not_conj_blockUpperTriangular`: order-`19` subgroups
  avoid every conjugate of `blockUpperTriangular`, and a maximal subgroup outside that conjugacy
  class exists.

## Source correspondence

- `main.tex` (arXiv:2303.14393v1), Section 5:
  absence of orders `27` and `9`, Sylow `19` normalizer, repaired subgroup-size table, and
  existence of a maximal subgroup not conjugate to `blockUpperTriangular`.
-/

public section

namespace Papers.arxiv_2303_14393

open Matrix
open scoped MatrixGroups

/-! ### Absence of elements of orders `9` and `27` -/

private lemma upper_two_pow (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (h10 : M 1 0 = 0) :
    ∀ k : ℕ, (M ^ k) 0 0 = M 0 0 ^ k ∧ (M ^ k) 1 0 = 0 ∧ (M ^ k) 1 1 = M 1 1 ^ k
  | 0 => by simp
  | k + 1 => by
      obtain ⟨h00, h10k, h11⟩ := upper_two_pow M h10 k
      rw [pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h10, pow_succ]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h10k, h10]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, h11, h10k, pow_succ]

private lemma cayley_hamilton_two (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) :
    M ^ 2 = M.trace • M - M.det • 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;>
    ring

private def stepPow (t d : ZMod 7) : ℕ → ZMod 7 × ZMod 7
  | 0 => (0, 1)
  | n + 1 =>
      let p := stepPow t d n
      (p.1 * t + p.2, -(p.1 * d))

private lemma pow_eq_stepPow (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (n : ℕ) :
    M ^ n = (stepPow M.trace M.det n).1 • M + (stepPow M.trace M.det n).2 • 1 := by
  induction n with
  | zero => simp [stepPow]
  | succ n ih =>
      rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two,
        cayley_hamilton_two M]
      ext i j
      simp only [stepPow, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring

private lemma gl2_pow_three_eq_one_of_pow_nine {B : GL (Fin 2) (ZMod 7)} (hB : B ^ 9 = 1) :
    B ^ 3 = 1 := by
  by_cases heig : ∃ μ : ZMod 7, ∃ v : Fin 2 → ZMod 7, v ≠ 0 ∧ B.val *ᵥ v = μ • v
  · obtain ⟨μ, v, hv0, hv⟩ := heig
    let w : Fin 2 → ZMod 7 := if v 0 ≠ 0 then ![0, 1] else ![1, 0]
    let Pmat : Matrix (Fin 2) (Fin 2) (ZMod 7) := !![v 0, w 0; v 1, w 1]
    have hPdet : Pmat.det ≠ 0 := by
      by_cases hv00 : v 0 = 0
      · have hv01 : v 1 ≠ 0 := by
          intro h1
          apply hv0
          ext i
          fin_cases i <;> simp [hv00, h1]
        simp [Pmat, w, hv00, Matrix.det_fin_two_of, hv01]
      · simp [Pmat, w, hv00, Matrix.det_fin_two_of]
    let P : GL (Fin 2) (ZMod 7) := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hPdet
    have hPv : P.val *ᵥ ![1, 0] = v := by
      ext i
      fin_cases i <;> simp [P, Pmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let C : GL (Fin 2) (ZMod 7) := P⁻¹ * B * P
    have hC_pow (k : ℕ) : C ^ k = P⁻¹ * B ^ k * P := by
      calc C ^ k = (P⁻¹ * B * (P⁻¹)⁻¹) ^ k := by simp [C]
        _ = P⁻¹ * B ^ k * (P⁻¹)⁻¹ := conj_pow
        _ = P⁻¹ * B ^ k * P := by simp
    have hCv : C.val *ᵥ ![1, 0] = μ • ![1, 0] := by
      calc C.val *ᵥ ![1, 0]
          = (P⁻¹.val * B.val * P.val) *ᵥ ![1, 0] := by simp [C]
        _ = (P⁻¹.val * (B.val * P.val)) *ᵥ ![1, 0] := by rw [mul_assoc]
        _ = P⁻¹.val *ᵥ (B.val *ᵥ (P.val *ᵥ ![1, 0])) := by simp only [Matrix.mulVec_mulVec]
        _ = P⁻¹.val *ᵥ (μ • v) := by rw [hPv, hv]
        _ = μ • (P⁻¹.val *ᵥ (P.val *ᵥ ![1, 0])) := by rw [Matrix.mulVec_smul, hPv]
        _ = μ • ((P⁻¹ * P).val *ᵥ ![1, 0]) := by simp [Matrix.mulVec_mulVec]
        _ = μ • ![1, 0] := by simp
    have hC10 : C.val 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hCv 1
    have hC9 : C ^ 9 = 1 := by
      rw [hC_pow 9, hB, mul_one, inv_mul_cancel]
    have hC9val : C.val ^ 9 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hC9, Units.val_one]
    obtain ⟨h90, _, h91⟩ := upper_two_pow C.val hC10 9
    have hpow9 : ∀ x : ZMod 7, x ^ 9 = 1 → x ^ 3 = 1 := by decide
    have hC00_3 : C.val 0 0 ^ 3 = 1 := hpow9 _ (by rw [← h90, hC9val]; simp)
    have hC11_3 : C.val 1 1 ^ 3 = 1 := hpow9 _ (by rw [← h91, hC9val]; simp)
    obtain ⟨h30, h310, h31⟩ := upper_two_pow C.val hC10 3
    have hC3val : (C ^ 3).val = !![1, (C ^ 3).val 0 1; 0, 1] := by
      rw [Units.val_pow_eq_pow_val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h30, h310, h31, hC00_3, hC11_3]
    set x : ZMod 7 := (C ^ 3).val 0 1
    have hC9_cube : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ 3 = 1 := by
      rw [← hC3val, ← Units.val_pow_eq_pow_val, ← pow_mul, show 3 * 3 = 9 from rfl, hC9,
        Units.val_one]
    have hx3 : 3 * x = 0 := by
      have h01 := congrFun (congrFun hC9_cube 0) 1
      rw [pow_three] at h01
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      linear_combination h01
    have hx : x = 0 := (mul_eq_zero.mp hx3).resolve_left (by decide)
    have hC3 : C ^ 3 = 1 := by
      apply Units.ext
      rw [hC3val, hx, Units.val_one]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hC3' : P⁻¹ * B ^ 3 * P = 1 := (hC_pow 3).symm.trans hC3
    calc B ^ 3 = P * (P⁻¹ * B ^ 3 * P) * P⁻¹ := by group
      _ = 1 := by rw [hC3']; simp
  · have hno_scal : ∀ r : ZMod 7, B.val ≠ Matrix.scalar (Fin 2) r := by
      intro r hr
      apply heig
      refine ⟨r, ![1, 0], fun h ↦ (by decide : (1 : ZMod 7) ≠ 0) (congrFun h 0), ?_⟩
      ext i
      fin_cases i <;> simp [hr, Matrix.scalar_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    set t : ZMod 7 := B.val.trace
    set d : ZMod 7 := B.val.det
    have hB9 : B.val ^ 9 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hB, Units.val_one]
    have hlin : (stepPow t d 9).1 • B.val + (stepPow t d 9).2 • (1 : Matrix _ _ _) = 1 := by
      rw [← pow_eq_stepPow B.val 9, hB9]
    have hc9 : (stepPow t d 9).1 = 0 := by
      by_contra hc
      apply hno_scal ((stepPow t d 9).1⁻¹ * (1 - (stepPow t d 9).2))
      have hsmul : (stepPow t d 9).1 • B.val =
          (1 - (stepPow t d 9).2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
        ext i j
        have hij := congrFun (congrFun hlin i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
        simp only [Matrix.smul_apply, smul_eq_mul]
        linear_combination hij
      ext i j
      have hij := congrArg ((stepPow t d 9).1⁻¹ * ·) (congrFun (congrFun hsmul i) j)
      simp only [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hij
      simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, mul_assoc] using hij
    have he9 : (stepPow t d 9).2 = 1 := by
      have h00 := congrFun (congrFun hlin 0) 0
      simp only [hc9, zero_smul, zero_add, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_eq, mul_one] at h00
      exact h00
    have hdet_poly : ∀ μ : ZMod 7, μ ^ 2 - t * μ + d ≠ 0 := by
      intro μ hμ
      have hdet0 : (Matrix.scalar (Fin 2) μ - B.val).det = 0 := by
        have hEq : (Matrix.scalar (Fin 2) μ - B.val).det = μ ^ 2 - t * μ + d := by
          simp [Matrix.det_fin_two, Matrix.scalar_apply, Matrix.trace, Fin.sum_univ_two, t, d]
          ring
        rw [hEq, hμ]
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      apply heig
      refine ⟨μ, v, hv0, ?_⟩
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      ext i
      have hi := congrFun hv i
      fin_cases i <;>
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.scalar_apply] using hi.symm
    have hstep : ∀ p : ZMod 7 × ZMod 7,
        (∀ μ : ZMod 7, μ ^ 2 - p.1 * μ + p.2 ≠ 0) →
        (stepPow p.1 p.2 9).1 = 0 → (stepPow p.1 p.2 9).2 = 1 →
        (stepPow p.1 p.2 3).1 = 0 ∧ (stepPow p.1 p.2 3).2 = 1 := by
      decide
    obtain ⟨hc3, he3⟩ := hstep (t, d) hdet_poly hc9 he9
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, pow_eq_stepPow B.val 3]
    change (stepPow t d 3).1 • B.val + (stepPow t d 3).2 • (1 : Matrix _ _ _) = _
    rw [hc3, he3, zero_smul, zero_add, one_smul, Units.val_one]

private def botRight (M : SL(3, ZMod 7)) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  !![M.1 1 1, M.1 1 2; M.1 2 1, M.1 2 2]

private lemma botRight_mul {X Y : SL(3, ZMod 7)}
    (hX : X ∈ blockUpperTriangular) (hY : Y ∈ blockUpperTriangular) :
    (X * Y).1 0 0 = X.1 0 0 * Y.1 0 0 ∧ botRight (X * Y) = botRight X * botRight Y := by
  rw [mem_blockUpperTriangular_iff] at hX hY
  refine ⟨?_, ?_⟩
  · simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, hY.1, hY.2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [botRight, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, hX.1, hX.2]

private lemma botRight_pow {X : SL(3, ZMod 7)} (hX : X ∈ blockUpperTriangular) (k : ℕ) :
    (X ^ k).1 0 0 = X.1 0 0 ^ k ∧ botRight (X ^ k) = botRight X ^ k := by
  induction k with
  | zero =>
      refine ⟨by simp, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [botRight]
  | succ k ih =>
      have hk : X ^ k ∈ blockUpperTriangular := blockUpperTriangular.pow_mem hX k
      obtain ⟨h00, hbr⟩ := botRight_mul hk hX
      rw [pow_succ, pow_succ, h00, ih.1, hbr, ih.2]
      exact ⟨rfl, rfl⟩

/-- `SL(3, ZMod 7)` contains no elements of order `9`. -/
theorem no_element_of_order_nine (M : SL(3, ZMod 7)) : orderOf M ≠ 9 := by
  intro h9
  have hnot : ¬ HasNoEigenvalue M := by
    intro hno
    rcases orderOf_eq_19_or_57_of_noEigen hno with h19 | h57 <;> omega
  obtain ⟨g, hg⟩ := (not_hasNoEigenvalue_iff_exists_conj_mem_blockUpperTriangular M).mp hnot
  set A' : SL(3, ZMod 7) := g * M * g⁻¹
  have hordA' : orderOf A' = 9 := by
    have hconj : IsConj M A' := isConj_iff.mpr ⟨g, rfl⟩
    exact (orderOf_eq_of_isConj hconj).symm.trans h9
  have hA'9 : A' ^ 9 = 1 := hordA' ▸ pow_orderOf_eq_one A'
  have hmem := mem_blockUpperTriangular_iff.mp hg
  have hdetSplit : A'.1 0 0 * (botRight A').det = 1 := by
    have hd := A'.2
    rw [Matrix.det_fin_three, hmem.1, hmem.2] at hd
    dsimp only [botRight]
    rw [Matrix.det_fin_two_of]
    linear_combination hd
  have hBdet : (botRight A').det ≠ 0 := right_ne_zero_of_mul_eq_one hdetSplit
  let B : GL (Fin 2) (ZMod 7) := Matrix.GeneralLinearGroup.mkOfDetNeZero (botRight A') hBdet
  obtain ⟨h00_9, hbr_9⟩ := botRight_pow hg 9
  have ha9 : A'.1 0 0 ^ 9 = 1 := by
    rw [← h00_9, hA'9, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq]
  have ha3 : A'.1 0 0 ^ 3 = 1 :=
    (by decide : ∀ x : ZMod 7, x ^ 9 = 1 → x ^ 3 = 1) (A'.1 0 0) ha9
  have hB9 : B ^ 9 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    have hBval : B.val = botRight A' := rfl
    rw [hBval, ← hbr_9, hA'9]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [botRight]
  have hB3 : B ^ 3 = 1 := gl2_pow_three_eq_one_of_pow_nine hB9
  have hmem3 := mem_blockUpperTriangular_iff.mp (blockUpperTriangular.pow_mem hg 3)
  obtain ⟨h00_3, hbr_3⟩ := botRight_pow hg 3
  have hB3val : botRight (A' ^ 3) = 1 := by
    rw [hbr_3]
    have hBval : B.val = botRight A' := rfl
    rw [← hBval, ← Units.val_pow_eq_pow_val, hB3, Units.val_one]
  set x : ZMod 7 := (A' ^ 3).1 0 1
  set y : ZMod 7 := (A' ^ 3).1 0 2
  have hA'3_mat : (A' ^ 3).1 = mat3 1 x y 0 1 0 0 0 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        mat3_00, mat3_01, mat3_02, mat3_10, mat3_11, mat3_12, mat3_20, mat3_21, mat3_22]
    · rw [h00_3, ha3]
    · rfl
    · rfl
    · exact hmem3.1
    · exact congrFun (congrFun hB3val 0) 0
    · exact congrFun (congrFun hB3val 0) 1
    · exact hmem3.2
    · exact congrFun (congrFun hB3val 1) 0
    · exact congrFun (congrFun hB3val 1) 1
  have hcube : (mat3 1 x y 0 1 0 0 0 1) ^ 3 = 1 := by
    rw [← hA'3_mat, ← Matrix.SpecialLinearGroup.coe_pow, ← pow_mul, show 3 * 3 = 9 from rfl,
      hA'9, Matrix.SpecialLinearGroup.coe_one]
  have hx3 : 3 * x = 0 := by
    have h01 := congrFun (congrFun hcube 0) 1
    rw [pow_three] at h01
    simp only [Matrix.mul_apply, Fin.sum_univ_three, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11,
      mat3_12, mat3_20, mat3_21, mat3_22,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
    linear_combination h01
  have hy3 : 3 * y = 0 := by
    have h02 := congrFun (congrFun hcube 0) 2
    rw [pow_three] at h02
    simp only [Matrix.mul_apply, Fin.sum_univ_three, mat3_00, mat3_01, mat3_02, mat3_10, mat3_11,
      mat3_12, mat3_20, mat3_21, mat3_22,
      Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)] at h02
    linear_combination h02
  have hx0 : x = 0 := (mul_eq_zero.mp hx3).resolve_left (by decide)
  have hy0 : y = 0 := (mul_eq_zero.mp hy3).resolve_left (by decide)
  have hA'3 : A' ^ 3 = 1 := by
    apply Subtype.ext
    rw [hA'3_mat, hx0, hy0, Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hdvd : orderOf A' ∣ 3 := orderOf_dvd_of_pow_eq_one hA'3
  rw [hordA'] at hdvd
  exact absurd hdvd (by decide)

/-- `SL(3, ZMod 7)` contains no elements of order `27`. -/
theorem no_element_of_order_twenty_seven (M : SL(3, ZMod 7)) : orderOf M ≠ 27 := by
  intro h27
  have h9 : orderOf (M ^ 3) = 9 := by
    rw [orderOf_pow' M (by decide : 3 ≠ 0), h27]
    decide
  exact no_element_of_order_nine (M ^ 3) h9

/-! ### Normalizer of a Sylow `19`-subgroup -/

/-- The normalizer of any Sylow `19`-subgroup of `SL(3, ZMod 7)` has cardinality `3 ^ 2 * 19`. -/
theorem natCard_normalizer_sylow19 (P : Sylow 19 SL(3, ZMod 7)) :
    Nat.card (Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) : Subgroup SL(3, ZMod 7)) =
      3 ^ 2 * 19 := by
  have hidx : (Subgroup.normalizer (P : Set SL(3, ZMod 7))).index = 2 ^ 5 * 3 * 7 ^ 3 := by
    rw [← sylow19_summary_SL3.2.2.2.2 P, natCard_sylow19_eq]
  have hlag := Subgroup.index_mul_card (Subgroup.normalizer (P : Set SL(3, ZMod 7)))
  rw [hidx, natCard_SL3F7] at hlag
  change 2 ^ 5 * 3 * 7 ^ 3 *
      Nat.card (Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) : Subgroup SL(3, ZMod 7)) =
    2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19 at hlag
  omega

/-- The center of `SL(3, ZMod 7)` is contained in the normalizer of every Sylow `19`-subgroup. -/
theorem center_le_normalizer_sylow19 (P : Sylow 19 SL(3, ZMod 7)) :
    Subgroup.center SL(3, ZMod 7) ≤ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :=
  Subgroup.center_le_normalizer (P : Set SL(3, ZMod 7))

/-- For any Sylow `19`-subgroup `P` of `SL(3, ZMod 7)`, `P ⊔ Z(SL(3, ZMod 7))` is contained in
`N(P)` and has cardinality `3 * 19`. -/
theorem sup_center_le_normalizer_sylow19 (P : Sylow 19 SL(3, ZMod 7)) :
    (P : Subgroup SL(3, ZMod 7)) ⊔ Subgroup.center SL(3, ZMod 7) ≤
        Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) ∧
      Nat.card ((P : Subgroup SL(3, ZMod 7)) ⊔ Subgroup.center SL(3, ZMod 7) :
        Subgroup SL(3, ZMod 7)) = 3 * 19 := by
  refine ⟨sup_le Subgroup.le_normalizer (center_le_normalizer_sylow19 P), ?_⟩
  let H : Subgroup SL(3, ZMod 7) := P
  let Z : Subgroup SL(3, ZMod 7) := Subgroup.center SL(3, ZMod 7)
  have hcop : Nat.Coprime (Nat.card Z) (Nat.card H) := by
    rw [natCard_center_SL3, natCard_sylow19 P]
    decide
  have hinf : Z ⊓ H = ⊥ := (Subgroup.disjoint_of_coprime_natCard hcop).eq_bot
  have hrelH : Z.relIndex H = 19 := by
    have hmul := Z.relIndex_mul_card (K := H)
    rw [hinf, Subgroup.card_bot, mul_one, natCard_sylow19 P] at hmul
    exact hmul
  have hrelSup : Z.relIndex (H ⊔ Z) = 19 := by
    rw [Subgroup.relIndex_sup_right, hrelH]
  have hmulSup := Z.relIndex_mul_card (K := H ⊔ Z)
  have hinfSup : Z ⊓ (H ⊔ Z) = Z := inf_of_le_left le_sup_right
  rw [hrelSup, hinfSup, natCard_center_SL3] at hmulSup
  exact hmulSup.symm

/-! ### Repaired subgroup-size table for subgroups containing `P` -/

/-- For a subgroup `H` containing a Sylow `19`-subgroup `P`, the normalizer of `P` inside `H`
has cardinality `19`, `3 * 19`, or `3 ^ 2 * 19`. -/
theorem natCard_normalizer_in_subgroup_sylow19 (P : Sylow 19 SL(3, ZMod 7))
    {H : Subgroup SL(3, ZMod 7)} (hPH : (P : Subgroup SL(3, ZMod 7)) ≤ H) :
    Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) : Subgroup SL(3, ZMod 7)) ∈
      ({19, 3 * 19, 3 ^ 2 * 19} : Finset ℕ) := by
  let NH : Subgroup SL(3, ZMod 7) := H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7))
  have hP_le : (P : Subgroup SL(3, ZMod 7)) ≤ NH := le_inf hPH Subgroup.le_normalizer
  have h19 : 19 ∣ Nat.card NH := by
    rw [← natCard_sylow19 P]
    exact Subgroup.card_dvd_of_le hP_le
  have hN : Nat.card NH ∣ 3 ^ 2 * 19 := by
    rw [← natCard_normalizer_sylow19 P]
    exact Subgroup.card_dvd_of_le inf_le_right
  rcases h19 with ⟨k, hk⟩
  have hk9 : k ∣ 9 := by
    rw [hk, show 3 ^ 2 * 19 = 19 * 9 from by norm_num] at hN
    exact Nat.dvd_of_mul_dvd_mul_left (by decide) hN
  have hk_cases : k = 1 ∨ k = 3 ∨ k = 9 := by
    have hk_le : k ≤ 9 := Nat.le_of_dvd (by decide) hk9
    have haux : ∀ m : Fin 10, (m : ℕ) ∣ 9 → (m : ℕ) = 1 ∨ (m : ℕ) = 3 ∨ (m : ℕ) = 9 := by
      decide
    exact haux ⟨k, by omega⟩ hk9
  have hNH_eq : Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) = Nat.card NH := rfl
  rw [hNH_eq, hk]
  rcases hk_cases with rfl | rfl | rfl <;> decide

/-- First row (`19`-normalizer case) of the repaired subgroup-size table. -/
def subgroupSizeRow1 : Finset ℕ :=
  {19, 2 ^ 5 * 3 * 19, 7 ^ 3 * 19, 2 ^ 4 * 3 ^ 2 * 7 * 19,
   2 ^ 3 * 3 ^ 3 * 7 ^ 2 * 19, 2 ^ 5 * 3 * 7 ^ 3 * 19}

lemma subgroupSizeRow1_def :
    subgroupSizeRow1 =
      {19, 2 ^ 5 * 3 * 19, 7 ^ 3 * 19, 2 ^ 4 * 3 ^ 2 * 7 * 19,
       2 ^ 3 * 3 ^ 3 * 7 ^ 2 * 19, 2 ^ 5 * 3 * 7 ^ 3 * 19} := by
  rfl

/-- Second row (`3 * 19`-normalizer case) of the repaired subgroup-size table. -/
def subgroupSizeRow2 : Finset ℕ :=
  {3 * 19, 2 ^ 5 * 3 ^ 2 * 19, 7 ^ 3 * 3 * 19, 2 ^ 4 * 3 ^ 3 * 7 * 19,
   2 ^ 5 * 3 ^ 2 * 7 ^ 3 * 19}

lemma subgroupSizeRow2_def :
    subgroupSizeRow2 =
      {3 * 19, 2 ^ 5 * 3 ^ 2 * 19, 7 ^ 3 * 3 * 19, 2 ^ 4 * 3 ^ 3 * 7 * 19,
       2 ^ 5 * 3 ^ 2 * 7 ^ 3 * 19} := by
  rfl

/-- Third row (`3 ^ 2 * 19`-normalizer case) of the repaired subgroup-size table. -/
def subgroupSizeRow3 : Finset ℕ :=
  {3 ^ 2 * 19, 2 ^ 5 * 3 ^ 3 * 19, 7 ^ 3 * 3 ^ 2 * 19, 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19}

lemma subgroupSizeRow3_def :
    subgroupSizeRow3 =
      {3 ^ 2 * 19, 2 ^ 5 * 3 ^ 3 * 19, 7 ^ 3 * 3 ^ 2 * 19, 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19} := by
  rfl

/-- All `15` valid subgroup cardinalities in the repaired subgroup-size table. -/
def subgroupSizeTable : Finset ℕ :=
  subgroupSizeRow1 ∪ subgroupSizeRow2 ∪ subgroupSizeRow3

lemma subgroupSizeTable_def :
    subgroupSizeTable = subgroupSizeRow1 ∪ subgroupSizeRow2 ∪ subgroupSizeRow3 := by
  rfl

private lemma natCard_normalizer_subtype_eq (P : Sylow 19 SL(3, ZMod 7))
    {H : Subgroup SL(3, ZMod 7)} (hPH : (P : Subgroup SL(3, ZMod 7)) ≤ H) :
    Nat.card (Subgroup.normalizer ((P.subtype hPH : Sylow 19 H) : Set H)) =
      Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
        Subgroup SL(3, ZMod 7)) := by
  let e : Subgroup.normalizer ((P.subtype hPH : Sylow 19 H) : Set H) ≃
      (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) : Subgroup SL(3, ZMod 7)) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, fun z ↦ by
        have hx := Subgroup.mem_normalizer_iff.mp x.2
        constructor
        · intro hz
          have hzH : (⟨z, hPH hz⟩ : H) ∈ (P.subtype hPH : Subgroup H) := hz
          exact (hx ⟨z, hPH hz⟩).mp hzH
        · intro hxz
          have hxzH : z ∈ H := by
            have hconjH : x.1.1 * z * x.1.1⁻¹ ∈ H := hPH hxz
            simpa [mul_assoc] using H.mul_mem (H.mul_mem (H.inv_mem x.1.2) hconjH) x.1.2
          have hmem : x.1 * ⟨z, hxzH⟩ * x.1⁻¹ ∈ (P.subtype hPH : Subgroup H) := hxz
          exact (hx ⟨z, hxzH⟩).mpr hmem⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, Subgroup.mem_normalizer_iff.mpr fun y ↦ by
        have hx := Subgroup.mem_normalizer_iff.mp x.2.2 y.1
        exact hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  exact Nat.card_congr e

/-- Any subgroup `H` of `SL(3, ZMod 7)` containing a Sylow `19`-subgroup `P` has cardinality
in `subgroupSizeTable`, matching the three normalizer cases `19`, `3 * 19`, and `3 ^ 2 * 19`. -/
theorem natCard_subgroup_mem_table_of_sylow19_le (P : Sylow 19 SL(3, ZMod 7))
    {H : Subgroup SL(3, ZMod 7)} (hPH : (P : Subgroup SL(3, ZMod 7)) ≤ H) :
    Nat.card H ∈ subgroupSizeTable ∧
      (Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
          Subgroup SL(3, ZMod 7)) = 19 → Nat.card H ∈ subgroupSizeRow1) ∧
      (Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
          Subgroup SL(3, ZMod 7)) = 3 * 19 → Nat.card H ∈ subgroupSizeRow2) ∧
      (Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
          Subgroup SL(3, ZMod 7)) = 3 ^ 2 * 19 → Nat.card H ∈ subgroupSizeRow3) := by
  let PH : Sylow 19 H := P.subtype hPH
  let NH := Subgroup.normalizer (PH : Set H)
  have hlagH : NH.index * Nat.card NH = Nat.card H := Subgroup.index_mul_card NH
  have hn19_eq : Nat.card (Sylow 19 H) = NH.index := PH.card_eq_index_normalizer
  have hNH_card : Nat.card NH =
      Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
        Subgroup SL(3, ZMod 7)) :=
    natCard_normalizer_subtype_eq P hPH
  have hH_eq : Nat.card H = Nat.card (Sylow 19 H) *
      Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
        Subgroup SL(3, ZMod 7)) := by
    rw [← hlagH, hn19_eq, hNH_card]
  have hdvdH : Nat.card H ∣ 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19 := by
    rw [← natCard_SL3F7]
    exact Subgroup.card_subgroup_dvd_card H
  have h19_NH : 19 ∣ Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) := by
    calc 19 = Nat.card (P : Subgroup SL(3, ZMod 7)) := (natCard_sylow19 P).symm
      _ ∣ Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
          Subgroup SL(3, ZMod 7)) :=
        Subgroup.card_dvd_of_le (le_inf hPH Subgroup.le_normalizer)
  have hn19_dvd : Nat.card (Sylow 19 H) ∣ 2 ^ 5 * 3 ^ 3 * 7 ^ 3 := by
    have hmul_dvd : Nat.card (Sylow 19 H) * 19 ∣ 2 ^ 5 * 3 ^ 3 * 7 ^ 3 * 19 :=
      dvd_trans (mul_dvd_mul_left _ h19_NH) (by rw [← hH_eq]; exact hdvdH)
    exact Nat.dvd_of_mul_dvd_mul_right (by decide) hmul_dvd
  have hn19_mod : Nat.card (Sylow 19 H) % 19 = 1 := by
    simpa [Nat.ModEq] using card_sylow_modEq_one 19 H
  have hcands := dvd_sylow19_candidates hn19_mod hn19_dvd
  have hrow1 : Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) = 19 → Nat.card H ∈ subgroupSizeRow1 := by
    intro hN
    rw [hH_eq, hN, subgroupSizeRow1_def]
    rcases hcands with h | h | h | h | h | h <;> rw [h] <;> simp
  have hrow2 : Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) = 3 * 19 → Nat.card H ∈ subgroupSizeRow2 := by
    intro hN
    rw [hH_eq, hN] at hdvdH ⊢
    rw [subgroupSizeRow2_def]
    rcases hcands with h | h | h | h | h | h <;> rw [h] at hdvdH ⊢
    · simp
    · simp
    · simp
    · simp
    · exact absurd hdvdH (by decide)
    · simp
  have hrow3 : Nat.card (H ⊓ Subgroup.normalizer (P : Subgroup SL(3, ZMod 7)) :
      Subgroup SL(3, ZMod 7)) = 3 ^ 2 * 19 → Nat.card H ∈ subgroupSizeRow3 := by
    intro hN
    rw [hH_eq, hN] at hdvdH ⊢
    rw [subgroupSizeRow3_def]
    rcases hcands with h | h | h | h | h | h <;> rw [h] at hdvdH ⊢
    · simp
    · simp
    · simp
    · exact absurd hdvdH (by decide)
    · exact absurd hdvdH (by decide)
    · simp
  refine ⟨?_, hrow1, hrow2, hrow3⟩
  have hNH_mem := natCard_normalizer_in_subgroup_sylow19 P hPH
  simp only [Finset.mem_insert, Finset.mem_singleton] at hNH_mem
  rw [subgroupSizeTable_def]
  rcases hNH_mem with hN | hN | hN
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hrow1 hN))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hrow2 hN))
  · exact Finset.mem_union_right _ (hrow3 hN)

/-! ### Order-`19` avoidance and non-conjugate maximal subgroups -/

/-- Every subgroup of `SL(3, ZMod 7)` of order `19` intersects every conjugate of
`blockUpperTriangular` trivially. -/
theorem inf_conj_blockUpperTriangular_eq_bot_of_natCard_eq_19
    {P : Subgroup SL(3, ZMod 7)} (hP : Nat.card P = 19) (g : SL(3, ZMod 7)) :
    P ⊓ Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  by_contra hx1
  rcases Subgroup.mem_inf.mp hx with ⟨hxP, hxC⟩
  have hord_dvd : orderOf (⟨x, hxP⟩ : P) ∣ 19 := by
    have h := orderOf_dvd_natCard (x := (⟨x, hxP⟩ : P))
    rwa [hP] at h
  have hord_eq : orderOf x = 19 := by
    have hsub : orderOf (⟨x, hxP⟩ : P) = orderOf x := Subgroup.orderOf_mk x hxP
    rw [hsub] at hord_dvd
    rcases (Nat.dvd_prime (Fact.out : Nat.Prime 19)).mp hord_dvd with h1 | h19
    · exact absurd (orderOf_eq_one_iff.mp h1) hx1
    · exact h19
  have hno : HasNoEigenvalue x := hasNoEigenvalue_of_orderOf_eq_19 hord_eq
  rcases hxC with ⟨y, hy, rfl⟩
  have hnot : ¬ HasNoEigenvalue (MulAut.conj g y) := by
    rw [not_hasNoEigenvalue_iff_exists_conj_mem_blockUpperTriangular]
    refine ⟨g⁻¹, ?_⟩
    have hg : g⁻¹ * MulAut.conj g y * (g⁻¹)⁻¹ = y := by
      rw [MulAut.conj_apply]
      group
    rwa [hg]
  exact hnot hno

/-- There exists a maximal subgroup of `SL(3, ZMod 7)` not conjugate to
`blockUpperTriangular`. -/
theorem exists_isCoatom_not_conj_blockUpperTriangular :
    ∃ M : Subgroup SL(3, ZMod 7), IsCoatom M ∧
      ∀ g : SL(3, ZMod 7),
        M ≠ Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular := by
  classical
  let P : Sylow 19 SL(3, ZMod 7) := Classical.arbitrary _
  have hP_ne_top : (P : Subgroup SL(3, ZMod 7)) ≠ ⊤ := by
    intro htop
    have hc : Nat.card (P : Subgroup SL(3, ZMod 7)) = Nat.card SL(3, ZMod 7) := by
      rw [htop]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    rw [natCard_sylow19 P, natCard_SL3F7] at hc
    norm_num at hc
  have : Finite (Subgroup SL(3, ZMod 7)) :=
    Finite.of_injective (fun K : Subgroup SL(3, ZMod 7) ↦ (K : Set SL(3, ZMod 7)))
      SetLike.coe_injective
  let S : Set (Subgroup SL(3, ZMod 7)) :=
    { K | (P : Subgroup SL(3, ZMod 7)) ≤ K ∧ K ≠ ⊤ }
  let s : Finset (Subgroup SL(3, ZMod 7)) := (Set.toFinite S).toFinset
  have hP_mem : (P : Subgroup SL(3, ZMod 7)) ∈ s :=
    (Set.Finite.mem_toFinset _).mpr ⟨le_rfl, hP_ne_top⟩
  obtain ⟨M, hMs, hMmax⟩ := Finset.exists_max_image s (fun K ↦ Nat.card K) ⟨P, hP_mem⟩
  have hMspec := (Set.Finite.mem_toFinset _).mp hMs
  have hM_coat : IsCoatom M := by
    rw [SetLike.isCoatom_iff]
    refine ⟨hMspec.2, fun K x hMK _ hxK ↦ ?_⟩
    by_contra hK_ne_top
    have hKs : K ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨hMspec.1.trans hMK, hK_ne_top⟩
    have hle_card : Nat.card K ≤ Nat.card M := hMmax K hKs
    have hEq : M = K := Subgroup.eq_of_le_of_card_ge hMK hle_card
    exact absurd (hEq ▸ hxK) ‹x ∉ M›
  refine ⟨M, hM_coat, fun g heq ↦ ?_⟩
  have hP_le : (P : Subgroup SL(3, ZMod 7)) ≤
      Subgroup.map (MulAut.conj g).toMonoidHom blockUpperTriangular := heq ▸ hMspec.1
  have hbot : (P : Subgroup SL(3, ZMod 7)) = ⊥ := by
    rw [← inf_of_le_left hP_le,
      inf_conj_blockUpperTriangular_eq_bot_of_natCard_eq_19 (natCard_sylow19 P) g]
  have hc : Nat.card (P : Subgroup SL(3, ZMod 7)) = 1 := by
    rw [hbot, Subgroup.card_bot]
  rw [natCard_sylow19 P] at hc
  omega

end Papers.arxiv_2303_14393
