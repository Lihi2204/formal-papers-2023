module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Papers.arxiv_2301_00388.KantorAlgebras
public import Papers.arxiv_2301_00388.MultiplicationW2Full

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 2.3 (Automorphisms of $W(2)$, Part 1): Charpoly Invariants and Left-Ideal Rigidity

Formalization of `main.tex` lines 1566–1775 (`arXiv:2301.00388v1`,
excluding `\remove`d corollary at lines 1635–1645), proved under standard Lean axioms.

Main declarations: `w2FullLeftMulMatrix`, `w2FullLeftBlock1`–`3`,
`w2FullLeftMul_charpoly_aut_invariant`, `w2FullLambda1`–`3`, `w2FullLeftAnnihilator` (`_eq_span`),
`submodule_eq_bot_of_basis_extend_subset_ideal`, `coord_ideal_eq_top_of_field`,
`coord_ideal_eq_top_of_eq_rank`, `exists_coord_isUnit_of_isLocalRing`, `free_submodule_rank_le`,
`submodule_eq_span_of_basis_subset_mem`, `submodule_eq_span_castLE` (`\eqref{equino}`),
`w2FullSpan03`/`47`/`45`/`67`, `w2Full_rank4_leftIdeal_eq_span03_of_exists_unit`,
`w2Full_dim4_leftIdeal_eq_span03_or_span47_field`,
`w2Full_rank4_leftIdeal_eq_span03_or_span47_local`, `w2FullAutBaseChange`,
`w2FullAut_map_span03_eq_self`, `w2Full_rank2_leftIdeal_coord03_eq_zero`,
`w2FullAut_e4_e5_eq`, `w2FullAut_e6_e7_eq` (`\eqref{cabraloca}`),
`w2FullAut_map_span45_eq_self`, `w2FullAut_map_span67_eq_self`, `w2FullAut_map_span47_eq_self`.

Source discrepancies: `\label{monkey}` (`1603–1618`) fails over `ℤ` (`m₀=(2), m₁=(3)`, `M=ℤ(2,3)`),
repaired via `⨆ i, m i ≠ ⊤`; `1621–1633` (`p_i(R)`/`< n` typos) fails over `ℤ` and `ℚ[t]/(t^2)`,
repaired for fields, full rank, and local rings; `1651` writes `k < n` for `k ≤ n`; `1685–1692`
fails over `ℤ[1/6]` and `ℚ × ℚ`, proved for fields and local basis-extending ideals;
`\label{lema30p}` (`1722–1730`) `R_r` fails for nilpotent `r ≠ 0`, proved unconditionally;
arithmetic/typo slips (`-4` omitted in `\Lambda_2` at `1695,1742,1766`, sign slip `1705`, `θ⁻¹` at
`1756`, `\lambda_6 = 0` typo at `1770`).
-/

public section
namespace Papers.arxiv_2301_00388
open Matrix NonAssocAlgebra Polynomial

/-! ### 1. Left multiplication matrix, charpoly, and $\Lambda_1, \Lambda_2, \Lambda_3$ -/

section LeftMulCharpoly

/-- `W2Full R` is a free finite `R`-module via `w2FullBasis R`. -/
instance instModuleFreeW2Full (R : Type*) [CommRing R] : Module.Free R (W2Full R) :=
  Module.Free.of_basis (w2FullBasis R)
instance instModuleFiniteW2Full (R : Type*) [CommRing R] : Module.Finite R (W2Full R) :=
  Module.Finite.of_basis (w2FullBasis R)

variable {R : Type*} [CommRing R]

/-- The $8 \times 8$ row-convention matrix of left multiplication by `w : W2Full R`. -/
noncomputable def w2FullLeftMulMatrix (w : W2Full R) : Matrix (Fin 8) (Fin 8) R :=
  Matrix.of fun i j ↦ (w * w2FullBasis R i).toFun j
/-- Upper-left $4 \times 4$ diagonal block of `w2FullLeftMulMatrix w`. -/
noncomputable def w2FullLeftBlock1 (w : W2Full R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ w2FullLeftMulMatrix w (Fin.castAdd 4 i) (Fin.castAdd 4 j)
/-- Middle $2 \times 2$ diagonal block (indices `4..5`) of `w2FullLeftMulMatrix w`. -/
noncomputable def w2FullLeftBlock2 (w : W2Full R) : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦
  w2FullLeftMulMatrix w (Fin.natAdd 4 (Fin.castAdd 2 i)) (Fin.natAdd 4 (Fin.castAdd 2 j))
/-- Lower-right $2 \times 2$ diagonal block (indices `6..7`) of `w2FullLeftMulMatrix w`. -/
noncomputable def w2FullLeftBlock3 (w : W2Full R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ w2FullLeftMulMatrix w (Fin.natAdd 6 i) (Fin.natAdd 6 j)

@[simp] theorem w2FullLeftMulMatrix_apply (w : W2Full R) (i j : Fin 8) :
    w2FullLeftMulMatrix w i j = (w * w2FullBasis R i).toFun j := (rfl)
@[simp] theorem w2FullLeftBlock1_apply (w : W2Full R) (i j : Fin 4) :
    w2FullLeftBlock1 w i j = (w * w2FullBasis R (Fin.castAdd 4 i)).toFun (Fin.castAdd 4 j) := (rfl)
@[simp] theorem w2FullLeftBlock2_apply (w : W2Full R) (i j : Fin 2) :
    w2FullLeftBlock2 w i j = (w * w2FullBasis R (Fin.natAdd 4 (Fin.castAdd 2 i))).toFun
      (Fin.natAdd 4 (Fin.castAdd 2 j)) := (rfl)
@[simp] theorem w2FullLeftBlock3_apply (w : W2Full R) (i j : Fin 2) :
    w2FullLeftBlock3 w i j = (w * w2FullBasis R (Fin.natAdd 6 i)).toFun (Fin.natAdd 6 j) := (rfl)

theorem w2FullLeftMulMatrix_eq_toMatrix_transpose (w : W2Full R) : w2FullLeftMulMatrix w =
    (LinearMap.toMatrix (w2FullBasis R) (w2FullBasis R) (LinearMap.mulLeft R w))ᵀ := by
  ext i j; simp [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]

private def fin8BlockEquiv : Fin 4 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 8 :=
  (Equiv.sumCongr (Equiv.refl (Fin 4)) finSumFinEquiv).trans finSumFinEquiv

theorem w2FullLeftMulMatrix_charpoly_eq_blocks (w : W2Full R) : (w2FullLeftMulMatrix w).charpoly =
    (w2FullLeftBlock1 w).charpoly * (w2FullLeftBlock2 w).charpoly *
      (w2FullLeftBlock3 w).charpoly := by
  have hre : Matrix.reindex fin8BlockEquiv.symm fin8BlockEquiv.symm (w2FullLeftMulMatrix w) =
      Matrix.fromBlocks (w2FullLeftBlock1 w) 0 0
        (Matrix.fromBlocks (w2FullLeftBlock2 w) 0 0 (w2FullLeftBlock3 w)) := by
    ext x y; rcases x with i | (i | i) <;> rcases y with j | (j | j) <;>
      first | rfl | (fin_cases i <;> fin_cases j <;> simp [fin8BlockEquiv, finSumFinEquiv])
  rw [← Matrix.charpoly_reindex fin8BlockEquiv.symm (w2FullLeftMulMatrix w), hre,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂, mul_assoc]

/-- Characteristic polynomial invariant $\Lambda_1(w) = 4(3\lambda_5 + \lambda_8)$ (`1594`). -/
def w2FullLambda1 (w : W2Full R) : R := 4 * (3 * w.toFun 4 + w.toFun 7)
/-- Characteristic polynomial invariant $\Lambda_2(w)$ (`main.tex:1595`). -/
def w2FullLambda2 (w : W2Full R) : R := -4 * (3 * w.toFun 0 ^ 2 + 3 * w.toFun 4 * w.toFun 0 -
  3 * w.toFun 7 * w.toFun 0 - 15 * w.toFun 4 ^ 2 - w.toFun 7 ^ 2 - 3 * w.toFun 1 * w.toFun 2 +
  3 * w.toFun 1 * w.toFun 5 + 3 * w.toFun 1 * w.toFun 6 - 12 * w.toFun 4 * w.toFun 7)
/-- Characteristic polynomial invariant $\Lambda_3(w)$ (`main.tex:1596`). -/
def w2FullLambda3 (w : W2Full R) : R := -2 * (3 * w.toFun 4 + w.toFun 7) *
  (18 * w.toFun 0 ^ 2 + 18 * w.toFun 4 * w.toFun 0 - 18 * w.toFun 7 * w.toFun 0 -
    27 * w.toFun 4 ^ 2 + w.toFun 7 ^ 2 - 18 * w.toFun 1 * w.toFun 2 +
    18 * w.toFun 1 * w.toFun 5 + 18 * w.toFun 1 * w.toFun 6 - 30 * w.toFun 4 * w.toFun 7)

private abbrev w2FullBlockT (w : W2Full R) : R := 3 * w.toFun 4 + w.toFun 7
private abbrev w2FullBlockU (w : W2Full R) : R := -(w.toFun 0 ^ 2) - w.toFun 0 * w.toFun 4 +
  w.toFun 0 * w.toFun 7 + 2 * w.toFun 4 ^ 2 + 2 * w.toFun 4 * w.toFun 7 + w.toFun 1 * w.toFun 2 -
  w.toFun 1 * w.toFun 5 - w.toFun 1 * w.toFun 6

private lemma charpoly_fin_two_eq {S : Type*} [CommRing S] (M : Matrix (Fin 2) (Fin 2) S)
    {t u : S} (ht : -(M 0 0 + M 1 1) = t) (hu : M 0 0 * M 1 1 - M 0 1 * M 1 0 = u) :
    M.charpoly = X ^ 2 + C t * X + C u := by
  rw [Matrix.charpoly, Matrix.det_fin_two, ← ht, ← hu]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, map_add, map_sub, map_neg, map_mul]; ring

private lemma w2FullLeftBlock2_charpoly_eq (w : W2Full R) :
    (w2FullLeftBlock2 w).charpoly = X ^ 2 + C (w2FullBlockT w) * X + C (w2FullBlockU w) :=
  charpoly_fin_two_eq _ (by simp [w2FullBlockT]; ring) (by simp [w2FullBlockU]; ring)

private lemma w2FullLeftBlock3_charpoly_eq_poly (w : W2Full R) :
    (w2FullLeftBlock3 w).charpoly = X ^ 2 + C (w2FullBlockT w) * X + C (w2FullBlockU w) := by
  have h6 : Fin.natAdd 6 (0 : Fin 2) = 6 := rfl; have h7 : Fin.natAdd 6 (1 : Fin 2) = 7 := rfl
  exact charpoly_fin_two_eq _ (by simp [h6, h7, w2FullBlockT]; ring)
    (by simp [h6, h7, w2FullBlockU]; ring)

theorem w2FullLeftBlock3_charpoly_eq (w : W2Full R) :
    (w2FullLeftBlock3 w).charpoly = (w2FullLeftBlock2 w).charpoly :=
  (w2FullLeftBlock3_charpoly_eq_poly w).trans (w2FullLeftBlock2_charpoly_eq w).symm

theorem w2FullLeftMulMatrix_charpoly_eq_linearMap (w : W2Full R) :
    (w2FullLeftMulMatrix w).charpoly = (LinearMap.mulLeft R w).charpoly := by
  rw [w2FullLeftMulMatrix_eq_toMatrix_transpose, Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix]

/-- Automorphisms of $W(2)_R$ preserve the characteristic polynomial of left multiplication. -/
theorem w2FullLeftMul_charpoly_aut_invariant (θ : NonUnitalAlgAut R (W2Full R)) (w : W2Full R) :
    (LinearMap.mulLeft R (θ w)).charpoly = (LinearMap.mulLeft R w).charpoly := by
  have hc : LinearMap.mulLeft R (θ w) =
      (NonAssocAlgebra.toLinearEquiv θ.toEquiv).conj (LinearMap.mulLeft R w) := by
    ext y; simp [LinearEquiv.conj_apply, map_mul]
  rw [hc, LinearEquiv.charpoly_conj]

theorem w2FullLeftMulMatrix_charpoly_aut_invariant (θ : NonUnitalAlgAut R (W2Full R))
    (w : W2Full R) : (w2FullLeftMulMatrix (θ w)).charpoly = (w2FullLeftMulMatrix w).charpoly := by
  rw [w2FullLeftMulMatrix_charpoly_eq_linearMap, w2FullLeftMulMatrix_charpoly_eq_linearMap,
    w2FullLeftMul_charpoly_aut_invariant]

private lemma det_sparse4 {S : Type*} [CommRing S] (M : Matrix (Fin 4) (Fin 4) S)
    (h03 : M 0 3 = 0) (h12 : M 1 2 = 0) (h13 : M 1 3 = 0) (h21 : M 2 1 = 0) (h30 : M 3 0 = 0)
    (h31 : M 3 1 = 0) : M.det = (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
      (M 2 2 * M 3 3 - M 2 3 * M 3 2) - M 0 2 * M 2 0 * M 1 1 * M 3 3 := by
  have hs : Fin.succ (2 : Fin 3) = 3 ∧ (1 : Fin 4).succAbove 0 = 0 ∧
      (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧
      (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧ (3 : Fin 4).succAbove 0 = 0 ∧
      (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.zero_succAbove, Fin.val_zero, Fin.val_one, Fin.val_two, hs.1, hs.2.1,
    hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
    hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2, h03, h12, h13, h21, h30, h31]; ring

private lemma w2FullLeftBlock1_charpoly_eq (w : W2Full R) :
    let t := w2FullBlockT w; let u := w2FullBlockU w
    (w2FullLeftBlock1 w).charpoly = X ^ 4 + C (2 * t) * X ^ 3 + C (10 * u - t ^ 2) * X ^ 2 +
      C (10 * t * u - 2 * t ^ 3) * X + C (w2FullLeftBlock1 w).det := by
  intro t u; let B := w2FullLeftBlock1 w
  have hb : B 0 3 = 0 ∧ B 1 2 = 0 ∧ B 1 3 = 0 ∧ B 2 1 = 0 ∧ B 3 0 = 0 ∧ B 3 1 = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [B, Fin.castAdd]
  have hz : ∀ {i j : Fin 4}, i ≠ j → B i j = 0 → B.charmatrix i j = 0 := fun hne hij ↦ by
    simp [Matrix.charmatrix_apply_ne B _ _ hne, hij]
  have hc0 : Fin.castAdd 4 (0 : Fin 4) = 0 := rfl; have hc1 : Fin.castAdd 4 (1 : Fin 4) = 1 := rfl
  have hc2 : Fin.castAdd 4 (2 : Fin 4) = 2 := rfl; have hc3 : Fin.castAdd 4 (3 : Fin 4) = 3 := rfl
  rw [Matrix.charpoly, det_sparse4 B.charmatrix (hz (by decide) hb.1) (hz (by decide) hb.2.1)
    (hz (by decide) hb.2.2.1) (hz (by decide) hb.2.2.2.1) (hz (by decide) hb.2.2.2.2.1)
    (hz (by decide) hb.2.2.2.2.2), det_sparse4 B hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1
    hb.2.2.2.2.2]
  simp only [B, w2FullLeftBlock1_apply, hc0, hc1, hc2, hc3, W2Full.mul_toFun_zero,
    W2Full.mul_toFun_one, W2Full.mul_toFun_two, W2Full.mul_toFun_three, w2FullBasis_toFun,
    Fin.reduceEq, ↓reduceIte, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    not_false_eq_true, mul_zero, mul_one, add_zero, zero_add, sub_zero, neg_zero, map_zero,
    map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, t, u]; ring

private lemma w2FullLeftMul_charpoly_coeffs (w : W2Full R) :
    (LinearMap.mulLeft R w).charpoly.coeff 7 = w2FullLambda1 w ∧
    (LinearMap.mulLeft R w).charpoly.coeff 6 = w2FullLambda2 w ∧
    (LinearMap.mulLeft R w).charpoly.coeff 5 = w2FullLambda3 w := by
  rw [← w2FullLeftMulMatrix_charpoly_eq_linearMap, w2FullLeftMulMatrix_charpoly_eq_blocks,
    w2FullLeftBlock3_charpoly_eq, mul_assoc, ← sq, w2FullLeftBlock2_charpoly_eq,
    w2FullLeftBlock1_charpoly_eq]
  set t := w2FullBlockT w; set u := w2FullBlockU w; set c0 := (w2FullLeftBlock1 w).det
  let d4 := c0 + 4 * t ^ 2 * u + (10 * u - t ^ 2) * (t ^ 2 + 2 * u) +
    (10 * t * u - 2 * t ^ 3) * (2 * t) + u ^ 2
  let d3 := c0 * (2 * t) + (10 * t * u - 2 * t ^ 3) * (t ^ 2 + 2 * u) +
    (10 * u - t ^ 2) * (2 * t * u) + 2 * t * u ^ 2
  let d2 := c0 * (t ^ 2 + 2 * u) + (10 * u - t ^ 2) * u ^ 2 +
    (10 * t * u - 2 * t ^ 3) * (2 * t * u)
  let d1 := c0 * (2 * t * u) + (10 * t * u - 2 * t ^ 3) * u ^ 2
  have hexp : (X ^ 4 + C (2 * t) * X ^ 3 + C (10 * u - t ^ 2) * X ^ 2 +
        C (10 * t * u - 2 * t ^ 3) * X + C c0) * (X ^ 2 + C t * X + C u) ^ 2 =
      X ^ 8 + C (4 * t) * X ^ 7 + C (12 * u + 4 * t ^ 2) * X ^ 6 + C (36 * t * u - 2 * t ^ 3) *
        X ^ 5 + (C d4 * X ^ 4 + C d3 * X ^ 3 + C d2 * X ^ 2 + C d1 * X + C (c0 * u ^ 2)) := by
    dsimp only [d4, d3, d2, d1]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
  rw [hexp]; simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
    Nat.reduceEqDiff, ↓reduceIte, zero_add, add_zero]
  exact ⟨by simp [w2FullLambda1, t], by simp only [w2FullLambda2, t, u]; ring,
    by simp only [w2FullLambda3, t, u]; ring⟩

theorem w2FullLambda1_eq_charpoly_coeff (w : W2Full R) :
    w2FullLambda1 w = (LinearMap.mulLeft R w).charpoly.coeff 7 :=
  (w2FullLeftMul_charpoly_coeffs w).1.symm
theorem w2FullLambda2_eq_charpoly_coeff (w : W2Full R) :
    w2FullLambda2 w = (LinearMap.mulLeft R w).charpoly.coeff 6 :=
  (w2FullLeftMul_charpoly_coeffs w).2.1.symm
theorem w2FullLambda3_eq_charpoly_coeff (w : W2Full R) :
    w2FullLambda3 w = (LinearMap.mulLeft R w).charpoly.coeff 5 :=
  (w2FullLeftMul_charpoly_coeffs w).2.2.symm

/-- Invariance of $\Lambda_1, \Lambda_2, \Lambda_3$ under `NonUnitalAlgAut R (W2Full R)`. -/
theorem w2FullLambda1_aut_invariant (θ : NonUnitalAlgAut R (W2Full R)) (w : W2Full R) :
    w2FullLambda1 (θ w) = w2FullLambda1 w := by
  simp only [w2FullLambda1_eq_charpoly_coeff, w2FullLeftMul_charpoly_aut_invariant]
theorem w2FullLambda2_aut_invariant (θ : NonUnitalAlgAut R (W2Full R)) (w : W2Full R) :
    w2FullLambda2 (θ w) = w2FullLambda2 w := by
  simp only [w2FullLambda2_eq_charpoly_coeff, w2FullLeftMul_charpoly_aut_invariant]
theorem w2FullLambda3_aut_invariant (θ : NonUnitalAlgAut R (W2Full R)) (w : W2Full R) :
    w2FullLambda3 (θ w) = w2FullLambda3 w := by
  simp only [w2FullLambda3_eq_charpoly_coeff, w2FullLeftMul_charpoly_aut_invariant]

end LeftMulCharpoly

/-! ### 2. Left annihilator of $W(2)_R$ (`main.tex:1599`) -/

section LeftAnnihilator

/-- The left annihilator `{a : W2Full R | ∀ b : W2Full R, a * b = 0}` of $W(2)_R$. -/
def w2FullLeftAnnihilator (R : Type*) [CommRing R] : Submodule R (W2Full R) where
  carrier := {a : W2Full R | ∀ b : W2Full R, a * b = 0}
  zero_mem' := zero_mul
  add_mem' ha hb c := by rw [add_mul, ha c, hb c, add_zero]
  smul_mem' _ _ ha c := by rw [smul_mul_assoc, ha c, smul_zero]

theorem w2FullLeftAnnihilator_def (R : Type*) [CommRing R] : (w2FullLeftAnnihilator R :
    Set (W2Full R)) = {a : W2Full R | ∀ b : W2Full R, a * b = 0} := (rfl)
@[simp] theorem mem_w2FullLeftAnnihilator_iff {R : Type*} [CommRing R] {a : W2Full R} :
    a ∈ w2FullLeftAnnihilator R ↔ ∀ b : W2Full R, a * b = 0 := Iff.rfl

theorem mem_w2FullLeftAnnihilator_iff_coords {R : Type*} [CommRing R] (a : W2Full R) :
    a ∈ w2FullLeftAnnihilator R ↔ a.toFun 1 = 0 ∧ a.toFun 0 = -(2 * a.toFun 4) ∧
      a.toFun 2 = a.toFun 5 + a.toFun 6 ∧ a.toFun 7 = -(3 * a.toFun 4) := by
  refine ⟨fun ha ↦ ?_, fun ⟨h1, h0, h2, h7⟩ b ↦ by
      apply w2Full_ext8 <;> simp [h0, h1, h2, h7] <;> ring⟩
  have h0 := congrArg (fun z : W2Full R ↦ z.toFun 0) (ha (w2FullBasis R 0))
  have h1 := congrArg (fun z : W2Full R ↦ z.toFun 7) (ha (w2FullBasis R 6))
  have h2 := congrArg (fun z : W2Full R ↦ z.toFun 0) (ha (w2FullBasis R 1))
  have h3 := congrArg (fun z : W2Full R ↦ z.toFun 1) (ha (w2FullBasis R 1))
  simp only [W2Full.mul_toFun_zero, W2Full.mul_toFun_one, W2Full.mul_toFun_seven,
    W2Full.zero_toFun, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte] at h0 h1 h2 h3
  have ha0 : a.toFun 0 = -(2 * a.toFun 4) := by linear_combination -h0
  exact ⟨by linear_combination h1, ha0, by linear_combination -h2,
    by linear_combination h3 + 3 * ha0⟩

/-- Left annihilator of $W(2)_R$: `R e₄ ⊕ R(2e₁ - e₅ + 3e₈) ⊕ R(e₃ + e₆) ⊕ R(e₃ + e₇)`. -/
theorem w2FullLeftAnnihilator_eq_span (R : Type*) [CommRing R] :
    w2FullLeftAnnihilator R = Submodule.span R {w2FullBasis R 3,
      (2 : R) • w2FullBasis R 0 - w2FullBasis R 4 + (3 : R) • w2FullBasis R 7,
      w2FullBasis R 2 + w2FullBasis R 5, w2FullBasis R 2 + w2FullBasis R 6} := by
  refine le_antisymm (fun a ha ↦ ?_) (Submodule.span_le.mpr ?_)
  · obtain ⟨h1, h0, h2, h7⟩ := (mem_w2FullLeftAnnihilator_iff_coords a).mp ha
    have heq : a = a.toFun 3 • w2FullBasis R 3 + (-a.toFun 4) • ((2 : R) • w2FullBasis R 0 -
        w2FullBasis R 4 + (3 : R) • w2FullBasis R 7) + a.toFun 5 • (w2FullBasis R 2 +
        w2FullBasis R 5) + a.toFun 6 • (w2FullBasis R 2 + w2FullBasis R 6) := by
      apply w2Full_ext8 <;> simp [h0, h1, h2, h7] <;> ring
    rw [heq]; refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rintro x (rfl | rfl | rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_w2FullLeftAnnihilator_iff_coords] <;> simp

end LeftAnnihilator

/-! ### 3. Repaired rank/basis lemmas (`\label{monkey}`, Lemma L1621, and `\eqref{equino}`) -/

section RankAndBasisLemmas

/-- Repaired `\label{monkey}` (`main.tex:1603–1618`): if `M ≤ W` has basis `u : Fin k → M`
extending to `v : Fin n → W` and `e`-coords of `M` lie in `m i` with `⨆ i, m i ≠ ⊤`, `M = ⊥`. -/
theorem submodule_eq_bot_of_basis_extend_subset_ideal {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] {n k : ℕ} (hkn : k ≤ n) (e : Module.Basis (Fin n) R W) (M : Submodule R W)
    (u : Module.Basis (Fin k) R M) (v : Module.Basis (Fin n) R W)
    (hv : ∀ i : Fin k, v (Fin.castLE hkn i) = (u i : W)) (m : Fin n → Ideal R)
    (hm : (⨆ i, m i) ≠ ⊤) (hM : ∀ x ∈ M, ∀ i : Fin n, e.repr x i ∈ m i) : M = ⊥ := by
  by_cases hk : k = 0
  · subst hk; rw [eq_bot_iff]; intro x hx
    exact congrArg Subtype.val (by rw [← u.sum_repr ⟨x, hx⟩]; simp : (⟨x, hx⟩ : M) = 0)
  · exfalso; let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    have h1 : (1 : R) = ∑ j : Fin n, e.repr (u i0 : W) j * v.coord (Fin.castLE hkn i0) (e j) :=
      calc (1 : R) = v.coord (Fin.castLE hkn i0) (v (Fin.castLE hkn i0)) := by
            simp [v.coord_apply, v.repr_self]
        _ = v.coord (Fin.castLE hkn i0) (∑ j : Fin n, e.repr (u i0 : W) j • e j) := by
            conv_lhs => rw [hv i0, ← e.sum_repr (u i0 : W)]
        _ = _ := by rw [v.coord_apply, map_sum]; simp [v.coord_apply]
    exact hm ((Ideal.eq_top_iff_one _).mpr (h1 ▸ Submodule.sum_mem _ fun j _ ↦
      Ideal.mul_mem_right _ _ (le_iSup m j (hM (u i0 : W) (u i0).2 j))))

/-- Over a field, every nonzero coordinate ideal `Submodule.map (e.coord i) M` equals `⊤`. -/
theorem coord_ideal_eq_top_of_field {F W : Type*} [Field F] [AddCommGroup W] [Module F W]
    {n : ℕ} (e : Module.Basis (Fin n) F W) (M : Submodule F W) (i : Fin n)
    (hne : Submodule.map (e.coord i) M ≠ ⊥) : Submodule.map (e.coord i) M = ⊤ :=
  (Ideal.eq_bot_or_top (Submodule.map (e.coord i) M)).resolve_left hne

/-- Full-rank repair of `main.tex:1621–1633`: when `k = n`, every coordinate ideal equals `⊤`. -/
theorem coord_ideal_eq_top_of_eq_rank {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {n : ℕ} (e : Module.Basis (Fin n) R W) (M : Submodule R W) (u : Module.Basis (Fin n) R M)
    (v : Module.Basis (Fin n) R W) (hv : ∀ i : Fin n, v i = (u i : W)) (i : Fin n) :
    Submodule.map (e.coord i) M = ⊤ := by
  rw [eq_top_iff]; intro r _
  have hei : e i ∈ M := by
    rw [← v.sum_repr (e i)]; exact Submodule.sum_mem _ fun j _ ↦ hv j ▸ M.smul_mem _ (u j).2
  exact ⟨r • e i, M.smul_mem r hei, by simp [e.coord_apply, e.repr_self]⟩

/-- Local-ring repair of `main.tex:1621–1633`: some coordinate projection of `M` hits a unit. -/
theorem exists_coord_isUnit_of_isLocalRing {R W : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup W] [Module R W] {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (e : Module.Basis (Fin n) R W) (M : Submodule R W) (u : Module.Basis (Fin k) R M)
    (v : Module.Basis (Fin n) R W) (hv : ∀ i : Fin k, v (Fin.castLE hkn i) = (u i : W)) :
    ∃ x ∈ M, ∃ i : Fin n, IsUnit (e.repr x i) := by
  by_contra hnone; push Not at hnone
  let m : Fin n → Ideal R := fun _ ↦ IsLocalRing.maximalIdeal R
  have hm : (⨆ i, m i) ≠ ⊤ :=
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top (iSup_le fun _ ↦ le_rfl)
  have hbot := submodule_eq_bot_of_basis_extend_subset_ideal hkn e M u v hv m hm
    fun x hx i ↦ (IsLocalRing.mem_maximalIdeal _).mpr (hnone x hx i)
  have h0 : u ⟨0, hk⟩ = 0 := Subtype.ext (by simpa [hbot] using (u ⟨0, hk⟩).2)
  exact one_ne_zero (by simpa [u.repr_self] using congrArg (fun w : M ↦ u.repr w ⟨0, hk⟩) h0 :
    (1 : R) = 0)

/-- Strong rank condition (`main.tex:1648–1651`): over `[Nontrivial R]`, `k ≤ n`. -/
theorem free_submodule_rank_le {R W : Type*} [CommRing R] [Nontrivial R] [AddCommGroup W]
    [Module R W] {n k : ℕ} (e : Module.Basis (Fin n) R W) (M : Submodule R W)
    (u : Module.Basis (Fin k) R M) : k ≤ n := by
  simpa using Module.Basis.card_le_card_of_submodule M e u

/-- Generalized `\eqref{equino}` (`main.tex:1652–1658`): free rank-`k` submodule containing
`k` distinct basis vectors `e (s i)` equals their span. -/
theorem submodule_eq_span_of_basis_subset_mem {R W : Type*} [CommRing R] [AddCommGroup W]
    [Module R W] {n k : ℕ} (e : Module.Basis (Fin n) R W) (M : Submodule R W)
    (u : Module.Basis (Fin k) R M) (s : Fin k → Fin n) (hs : Function.Injective s)
    (hmem : ∀ i : Fin k, e (s i) ∈ M) : M = Submodule.span R (Set.range fun i ↦ e (s i)) := by
  have hu_repr : ∀ z : M, (z : W) = ∑ q : Fin k, u.repr z q • (u q : W) := fun z ↦ by
    simp_rw [← Submodule.coe_smul, ← Submodule.coe_sum, u.sum_repr]
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ hmem i)
  let A : Matrix (Fin k) (Fin k) R := Matrix.of fun i q ↦ u.repr ⟨e (s i), hmem i⟩ q
  let B : Matrix (Fin k) (Fin k) R := Matrix.of fun q j ↦ e.repr (u q : W) (s j)
  have hAB : A * B = 1 := by
    ext i j
    have hs1 := congrArg (fun z : W ↦ e.repr z (s j)) (hu_repr ⟨e (s i), hmem i⟩)
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, map_sum, smul_eq_mul,
      Finsupp.single_apply, hs.eq_iff] using hs1.symm
  have hBA : B * A = 1 := _root_.mul_eq_one_comm.mp hAB; intro x hx
  have hxq : ∀ q : Fin k, (u q : W) = ∑ i : Fin k, B q i • e (s i) := fun q ↦ Eq.symm <| by
    calc ∑ i : Fin k, B q i • e (s i)
        = ∑ i : Fin k, ∑ r : Fin k, (B q i * A i r) • (u r : W) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [show e (s i) = ((⟨e (s i), hmem i⟩ : M) : W) from rfl, hu_repr, Finset.smul_sum]
              simp [A, smul_smul]
      _ = ∑ r : Fin k, (B * A) q r • (u r : W) := by
            rw [Finset.sum_comm]; simp [Matrix.mul_apply, Finset.sum_smul]
      _ = (u q : W) := by simp [hBA, Matrix.one_apply]
  rw [show x = ((⟨x, hx⟩ : M) : W) from rfl, hu_repr ⟨x, hx⟩]
  exact Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ <| (hxq q).symm ▸
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Formula `\eqref{equino}` (`main.tex:1652`) for the first `k` basis vectors `e 0, …, e_{k-1}`. -/
theorem submodule_eq_span_castLE {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    {n k : ℕ} (hkn : k ≤ n) (e : Module.Basis (Fin n) R W) (M : Submodule R W)
    (u : Module.Basis (Fin k) R M) (hmem : ∀ i : Fin k, e (Fin.castLE hkn i) ∈ M) :
    M = Submodule.span R (Set.range fun i : Fin k ↦ e (Fin.castLE hkn i)) :=
  submodule_eq_span_of_basis_subset_mem e M u (Fin.castLE hkn) (Fin.castLE_injective hkn) hmem

end RankAndBasisLemmas

/-! ### 4. Rank-4 left ideals and unconditional `span03` invariance -/

section RankFourLeftIdeals

section SpanDefs
variable {R : Type*} [CommRing R]

private lemma w2Aut_mul (θ : NonUnitalAlgAut R (W2Full R)) (x y : W2Full R) :
    θ (x * y) = θ x * θ y := map_mul θ.toEquiv x y
private lemma w2Aut_smul (θ : NonUnitalAlgAut R (W2Full R)) (r : R) (x : W2Full R) :
    θ (r • x) = r • θ x := map_smul θ.toEquiv r x
private lemma w2Aut_add (θ : NonUnitalAlgAut R (W2Full R)) (x y : W2Full R) :
    θ (x + y) = θ x + θ y := map_add θ.toEquiv x y
private lemma w2Aut_zero (θ : NonUnitalAlgAut R (W2Full R)) : θ 0 = 0 := map_zero θ.toEquiv
private lemma w2Aut_mul_eq_zero (θ : NonUnitalAlgAut R (W2Full R)) {x y : W2Full R}
    (h : x * y = 0) : θ x * θ y = 0 := by rw [← w2Aut_mul, h, w2Aut_zero]
private lemma w2Aut_mul_add_smul (θ : NonUnitalAlgAut R (W2Full R)) {x y z : W2Full R} {c : R}
    (h : x * y + c • z = 0) : θ x * θ y + c • θ z = 0 := by
  rw [← w2Aut_mul, ← w2Aut_smul, ← w2Aut_add, h, w2Aut_zero]

private lemma w2Full_toFun_sum {ι : Type*} (s : Finset ι) (f : ι → W2Full R) (k : Fin 8) :
    (∑ i ∈ s, f i).toFun k = ∑ i ∈ s, (f i).toFun k := by
  induction s using Finset.cons_induction with | empty => simp | cons _ _ _ ih => simp [ih]

private lemma w2Full_eq_sum_basis (z : W2Full R) :
    z = ∑ i : Fin 8, z.toFun i • w2FullBasis R i := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_eight]

private lemma mul2_0 [Invertible (2 : R)] {x : R} (h : 2 * x = 0) : x = 0 := by
  rw [← one_mul x, ← invOf_mul_self (2 : R), mul_assoc, h, mul_zero]
private lemma mul3_0 [Invertible (3 : R)] {x : R} (h : 3 * x = 0) : x = 0 := by
  rw [← one_mul x, ← invOf_mul_self (3 : R), mul_assoc, h, mul_zero]
private lemma mul4_0 [Invertible (2 : R)] {x : R} (h : 4 * x = 0) : x = 0 :=
  mul2_0 (mul2_0 (by linear_combination h))
private lemma mul12_0 [Invertible (2 : R)] [Invertible (3 : R)] {x : R} (h : 12 * x = 0) : x = 0 :=
  mul3_0 (mul4_0 (by linear_combination h))
private lemma mul24_0 [Invertible (2 : R)] [Invertible (3 : R)] {x : R} (h : 24 * x = 0) : x = 0 :=
  mul2_0 (mul12_0 (by linear_combination h))
private lemma mul48_0 [Invertible (2 : R)] [Invertible (3 : R)] {x : R} (h : 48 * x = 0) : x = 0 :=
  mul4_0 (mul12_0 (by linear_combination h))

variable (R) in
/-- Submodule $\bigoplus_{i=0}^3 R e_i$ (paper $e_1..e_4$) of $W(2)_R$. -/
noncomputable def w2FullSpan03 : Submodule R (W2Full R) :=
  Submodule.span R (Set.range fun i : Fin 4 ↦ w2FullBasis R (Fin.castAdd 4 i))
variable (R) in
/-- Submodule $\bigoplus_{i=4}^7 R e_i$ (paper $e_5..e_8$) of $W(2)_R$. -/
noncomputable def w2FullSpan47 : Submodule R (W2Full R) :=
  Submodule.span R (Set.range fun i : Fin 4 ↦ w2FullBasis R (Fin.natAdd 4 i))
variable (R) in
/-- Submodule $R e_4 \oplus R e_5$ (paper $R e_5 \oplus R e_6$) of $W(2)_R$. -/
noncomputable def w2FullSpan45 : Submodule R (W2Full R) :=
  Submodule.span R {w2FullBasis R 4, w2FullBasis R 5}
variable (R) in
/-- Submodule $R e_6 \oplus R e_7$ (paper $R e_7 \oplus R e_8$) of $W(2)_R$. -/
noncomputable def w2FullSpan67 : Submodule R (W2Full R) :=
  Submodule.span R {w2FullBasis R 6, w2FullBasis R 7}

private lemma fin8_lt4_or_ge4 (k : Fin 8) :
    (∃ i : Fin 4, Fin.castAdd 4 i = k) ∨ (∃ j : Fin 4, Fin.natAdd 4 j = k) := by
  by_cases hk : k.1 < 4
  · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨k.1 - 4, by omega⟩, Fin.ext (by simp; omega)⟩

private lemma mem_span_range4_iff (s t : Fin 4 → Fin 8) (hs : Function.Injective s)
    (hdisj : ∀ i j, s i ≠ t j) (hcov : ∀ k : Fin 8, (∃ i, s i = k) ∨ (∃ j, t j = k))
    (x : W2Full R) : x ∈ Submodule.span R (Set.range fun i ↦ w2FullBasis R (s i)) ↔
      ∀ j : Fin 4, x.toFun (t j) = 0 := by
  refine ⟨fun hx j ↦ ?_, fun hx ↦ ?_⟩
  · induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, rfl⟩; simp [w2FullBasis_toFun, hdisj i j]
    | zero => simp | add _ _ _ _ ha hb => simp [ha, hb] | smul _ _ _ ha => simp [ha]
  · have hsum : x = ∑ i : Fin 4, x.toFun (s i) • w2FullBasis R (s i) := by
      ext k; rw [w2Full_toFun_sum]; simp only [W2Full.smul_toFun, w2FullBasis_toFun]
      rcases hcov k with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp [hs.eq_iff]
      · simp [hx j, hdisj _ j]
    exact hsum ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem mem_w2FullSpan03_iff (x : W2Full R) :
    x ∈ w2FullSpan03 R ↔ ∀ i : Fin 4, x.toFun (Fin.natAdd 4 i) = 0 :=
  mem_span_range4_iff (Fin.castAdd 4) (Fin.natAdd 4) (Fin.castAdd_injective 4 4)
    (fun _ _ h ↦ by have := congrArg Fin.val h; simp at this; omega) fin8_lt4_or_ge4 x

theorem mem_w2FullSpan47_iff (x : W2Full R) :
    x ∈ w2FullSpan47 R ↔ ∀ i : Fin 4, x.toFun (Fin.castAdd 4 i) = 0 :=
  mem_span_range4_iff (Fin.natAdd 4) (Fin.castAdd 4) (Fin.natAdd_injective 4 4)
    (fun _ _ h ↦ by have := congrArg Fin.val h; simp at this; omega)
    (fun k ↦ (fin8_lt4_or_ge4 k).symm) x

theorem mem_w2FullSpan45_iff (x : W2Full R) : x ∈ w2FullSpan45 R ↔ x.toFun 0 = 0 ∧
    x.toFun 1 = 0 ∧ x.toFun 2 = 0 ∧ x.toFun 3 = 0 ∧ x.toFun 6 = 0 ∧ x.toFun 7 = 0 := by
  rw [w2FullSpan45, Submodule.mem_span_pair]; refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ by simp, fun h ↦ ?_⟩
  exact ⟨x.toFun 4, x.toFun 5, by apply w2Full_ext8 <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩

theorem mem_w2FullSpan67_iff (x : W2Full R) : x ∈ w2FullSpan67 R ↔ x.toFun 0 = 0 ∧
    x.toFun 1 = 0 ∧ x.toFun 2 = 0 ∧ x.toFun 3 = 0 ∧ x.toFun 4 = 0 ∧ x.toFun 5 = 0 := by
  rw [w2FullSpan67, Submodule.mem_span_pair]; refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ by simp, fun h ↦ ?_⟩
  exact ⟨x.toFun 6, x.toFun 7, by apply w2Full_ext8 <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩

private lemma span47_coords {x : W2Full R} (hx : x ∈ w2FullSpan47 R) :
    x.toFun 0 = 0 ∧ x.toFun 1 = 0 ∧ x.toFun 2 = 0 ∧ x.toFun 3 = 0 :=
  have h := (mem_w2FullSpan47_iff x).mp hx; ⟨h 0, h 1, h 2, h 3⟩

private lemma map_aut_isLeftIdeal (θ : NonUnitalAlgAut R (W2Full R)) (S : Submodule R (W2Full R))
    (hS : IsLeftIdealSubmodule R S) : IsLeftIdealSubmodule R
      (Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap S) := fun a _ hx ↦ by
  rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
  exact Submodule.mem_map.mpr ⟨θ⁻¹ a * y, hS _ y hy, by simp [w2Aut_mul]⟩

theorem w2FullSpan03_isLeftIdeal : IsLeftIdealSubmodule R (w2FullSpan03 R) := fun _ x hx ↦ by
  have hx' := (mem_w2FullSpan03_iff x).mp hx
  have h4 : x.toFun 4 = 0 := hx' 0; have h5 : x.toFun 5 = 0 := hx' 1
  have h6 : x.toFun 6 = 0 := hx' 2; have h7 : x.toFun 7 = 0 := hx' 3
  rw [mem_w2FullSpan03_iff]; intro i; fin_cases i <;> simp [h4, h5, h6, h7]
theorem w2FullSpan47_isLeftIdeal : IsLeftIdealSubmodule R (w2FullSpan47 R) := fun _ x hx ↦ by
  obtain ⟨h0, h1, h2, h3⟩ := span47_coords hx
  rw [mem_w2FullSpan47_iff]; intro i; fin_cases i <;> simp [h0, h1, h2, h3]
theorem w2FullSpan45_isLeftIdeal : IsLeftIdealSubmodule R (w2FullSpan45 R) := fun _ x hx ↦ by
  obtain ⟨h0, h1, h2, h3, h6, h7⟩ := (mem_w2FullSpan45_iff x).mp hx
  rw [mem_w2FullSpan45_iff]; simp [h0, h1, h2, h3, h6, h7]
theorem w2FullSpan67_isLeftIdeal : IsLeftIdealSubmodule R (w2FullSpan67 R) := fun _ x hx ↦ by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := (mem_w2FullSpan67_iff x).mp hx
  rw [mem_w2FullSpan67_iff]; simp [h0, h1, h2, h3, h4, h5]
end SpanDefs

private noncomputable def span03Basis (R : Type*) [CommRing R] :
    Module.Basis (Fin 4) R (w2FullSpan03 R) :=
  (Module.Basis.span ((w2FullBasis R).linearIndependent.comp (Fin.castAdd 4)
    (Fin.castAdd_injective 4 4))).map (LinearEquiv.ofEq _ _ rfl)

private lemma leftIdeal_coord03_smul_mem {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] {I : Submodule R (W2Full R)} (hI : IsLeftIdealSubmodule R I)
    {x : W2Full R} (hx : x ∈ I) (i : Fin 4) :
    ∀ j : Fin 4, x.toFun (Fin.castAdd 4 i) • w2FullBasis R (Fin.castAdd 4 j) ∈ I := by
  let e := w2FullBasis R
  have hext : ∀ {r : R}, r • e 0 ∈ I → ∀ j : Fin 4, r • e (Fin.castAdd 4 j) ∈ I := fun {r} hr0 j ↦
    have hr1 : r • e 1 ∈ I := (by apply w2Full_ext8 <;> simp [e] :
      ⅟(3 : R) • (e 1 * (r • e 0)) = r • e 1) ▸ I.smul_mem _ (hI _ _ hr0)
    have hr2 : r • e 2 ∈ I := (by apply w2Full_ext8 <;> simp [e] :
      -(⅟(2 : R)) • (e 2 * (r • e 0)) = r • e 2) ▸ I.smul_mem _ (hI _ _ hr0)
    have hr3 : r • e 3 ∈ I := (by apply w2Full_ext8 <;> simp [e] :
      -(⅟(3 : R)) • (e 2 * (r • e 2)) = r • e 3) ▸ I.smul_mem _ (hI _ _ hr2)
    by fin_cases j <;> assumption
  have he10 : ∀ {r : R}, r • e 1 ∈ I → r • e 0 ∈ I := fun {r} hr1 ↦
    (by apply w2Full_ext8 <;> simp [e] : -(e 2 * (r • e 1)) = r • e 0) ▸ I.neg_mem (hI _ _ hr1)
  refine hext ?_; fin_cases i
  · exact he10 ((by apply w2Full_ext8 <;> simp [e] : ⅟(2 : R) • (⅟(3 : R) •
      (e 7 * (e 1 * (e 4 * (e 0 * x))))) = x.toFun 0 • e 1) ▸
      I.smul_mem _ (I.smul_mem _ (hI _ _ (hI _ _ (hI _ _ (hI _ _ hx))))))
  · exact (by apply w2Full_ext8 <;> simp [e] : ⅟(2 : R) • (e 1 * (e 1 * (⅟(3 : R) • (⅟(2 : R) •
      (⅟(3 : R) • (e 2 * (e 2 * (e 2 * (e 0 * x))))))))) = x.toFun 1 • e 0) ▸
      I.smul_mem _ (hI _ _ (hI _ _ (I.smul_mem _ (I.smul_mem _ (I.smul_mem _
        (hI _ _ (hI _ _ (hI _ _ (hI _ _ hx)))))))))
  · exact he10 ((by apply w2Full_ext8 <;> simp [e] :
      ⅟(2 : R) • (⅟(3 : R) • (e 7 * (e 1 * (e 1 * x)))) = x.toFun 2 • e 1) ▸
      I.smul_mem _ (I.smul_mem _ (hI _ _ (hI _ _ (hI _ _ hx)))))
  · exact he10 ((by apply w2Full_ext8 <;> simp [e] :
      ⅟(2 : R) • (⅟(3 : R) • (e 1 * (e 1 * (e 1 * x)))) = x.toFun 3 • e 1) ▸
      I.smul_mem _ (I.smul_mem _ (hI _ _ (hI _ _ (hI _ _ hx)))))

/-- Lemma `\label{lema30}` (`main.tex:1662–1683`): rank-4 free left ideal with unit coordinate in
`0..3` equals `w2FullSpan03 R`. -/
theorem w2Full_rank4_leftIdeal_eq_span03_of_exists_unit {R : Type*} [CommRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] (I : Submodule R (W2Full R))
    (hI : IsLeftIdealSubmodule R I) (u : Module.Basis (Fin 4) R I)
    (hx : ∃ x ∈ I, ∃ i : Fin 4, IsUnit (x.toFun (Fin.castAdd 4 i))) : I = w2FullSpan03 R := by
  rcases hx with ⟨x, hxI, i, ⟨r, hr⟩⟩
  refine submodule_eq_span_castLE (by omega) (w2FullBasis R) I u fun j ↦ ?_
  have h1 := I.smul_mem ((r⁻¹ : Rˣ) : R) (leftIdeal_coord03_smul_mem hI hxI i j)
  rwa [smul_smul, ← hr, Units.inv_mul, one_smul] at h1

/-- Repaired field corollary (`main.tex:1685–1692`): 4-dim left ideal over a field (`char ≠ 2, 3`)
is `w2FullSpan03 F` or `w2FullSpan47 F`. -/
theorem w2Full_dim4_leftIdeal_eq_span03_or_span47_field {F : Type*} [Field F]
    [Invertible (2 : F)] [Invertible (3 : F)] (I : Submodule F (W2Full F))
    (hI : IsLeftIdealSubmodule F I) (hdim : Module.finrank F I = 4) :
    I = w2FullSpan03 F ∨ I = w2FullSpan47 F := by
  by_cases h : ∃ x ∈ I, ∃ i : Fin 4, IsUnit (x.toFun (Fin.castAdd 4 i))
  · exact Or.inl (w2Full_rank4_leftIdeal_eq_span03_of_exists_unit I hI
      ((Module.finBasis F I).reindex (Fintype.equivFinOfCardEq (by simp [hdim]))) h)
  · push Not at h
    have hle : I ≤ w2FullSpan47 F := fun x hx ↦ (mem_w2FullSpan47_iff x).mpr fun i ↦
      by_contra fun hne ↦ h x hx i (IsUnit.mk0 _ hne)
    have hli : LinearIndependent F (fun i : Fin 4 ↦ w2FullBasis F (Fin.natAdd 4 i)) :=
      (w2FullBasis F).linearIndependent.comp (Fin.natAdd 4 : Fin 4 → Fin 8)
        (Fin.natAdd_injective 4 4)
    exact Or.inr (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [w2FullSpan47, finrank_span_eq_card hli, Fintype.card_fin, hdim]))

private lemma mat4_det_not_mem_max_of_mul_map {R : Type*} [CommRing R] (M : Ideal R)
    (hM : M.IsMaximal) (A : Matrix (Fin 4) (Fin 4) R) (C : Matrix (Fin 4) (Fin 4) (R ⧸ M))
    (hAC : A.map (Ideal.Quotient.mk M) * C = 1) : A.det ∉ M := by
  intro hmem; have : M.IsMaximal := hM; let π := Ideal.Quotient.mk M
  have hdet_map : (A.map π).det = π A.det := (RingHom.map_det π A).symm
  have h1 : (1 : R ⧸ M) = 0 := by
    calc (1 : R ⧸ M) = (A.map π * C).det := by rw [hAC, Matrix.det_one]
      _ = π A.det * C.det := by rw [Matrix.det_mul, hdet_map]
      _ = 0 := by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, zero_mul]
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h1))

/-- Repaired local-ring corollary (`main.tex:1685–1692`): basis-extending rank-4 free left ideal
over a local ring (`1/2, 1/3 ∈ R`) equals `w2FullSpan03 R` or `w2FullSpan47 R`. -/
theorem w2Full_rank4_leftIdeal_eq_span03_or_span47_local {R : Type*} [CommRing R] [IsLocalRing R]
    [Invertible (2 : R)] [Invertible (3 : R)] (I : Submodule R (W2Full R))
    (hI : IsLeftIdealSubmodule R I) (u : Module.Basis (Fin 4) R I)
    (v : Module.Basis (Fin 8) R (W2Full R))
    (hv : ∀ i : Fin 4, v (Fin.castAdd 4 i) = (u i : W2Full R)) :
    I = w2FullSpan03 R ∨ I = w2FullSpan47 R := by
  by_cases h : ∃ x ∈ I, ∃ i : Fin 4, IsUnit (x.toFun (Fin.castAdd 4 i))
  · exact Or.inl (w2Full_rank4_leftIdeal_eq_span03_of_exists_unit I hI u h)
  · push Not at h; right; let 𝔪 := IsLocalRing.maximalIdeal R
    let B : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of fun i k ↦ (u i : W2Full R).toFun (Fin.natAdd 4 k)
    let E : Matrix (Fin 4) (Fin 4) R :=
      Matrix.of fun k j ↦ v.repr (w2FullBasis R (Fin.natAdd 4 k)) (Fin.castAdd 4 j)
    have hBE_mod : ∀ a b : Fin 4, (B * E) a b - (1 : Matrix (Fin 4) (Fin 4) R) a b ∈ 𝔪 := by
      intro a b
      have hrepr : ∑ k : Fin 8, (u a : W2Full R).toFun k *
          v.repr (w2FullBasis R k) (Fin.castAdd 4 b) = if a = b then 1 else 0 := by
        have hs : (∑ k : Fin 8, (u a : W2Full R).toFun k * v.repr (w2FullBasis R k)
            (Fin.castAdd 4 b)) = v.repr (u a : W2Full R) (Fin.castAdd 4 b) := by
          conv_rhs => rw [← (w2FullBasis R).sum_repr (u a : W2Full R)]
          simp [map_sum, smul_eq_mul]
        rw [hs, ← hv a, v.repr_self, Finsupp.single_apply]; simp [Fin.ext_iff]
      rw [Fin.sum_univ_add (a := 4) (b := 4)] at hrepr
      have hdiff : (B * E) a b - (1 : Matrix (Fin 4) (Fin 4) R) a b = -(∑ c : Fin 4,
          (u a : W2Full R).toFun (Fin.castAdd 4 c) *
            v.repr (w2FullBasis R (Fin.castAdd 4 c)) (Fin.castAdd 4 b)) := by
        rw [Matrix.mul_apply, Matrix.one_apply]; simp only [B, E, Matrix.of_apply]
        linear_combination hrepr
      exact hdiff ▸ 𝔪.neg_mem (Submodule.sum_mem 𝔪 fun c _ ↦
        Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (h _ (u a).2 c)))
    have hB_unit : IsUnit B := by
      rw [Matrix.isUnit_iff_isUnit_det, ← IsLocalRing.notMem_maximalIdeal]
      exact mat4_det_not_mem_max_of_mul_map 𝔪 (IsLocalRing.maximalIdeal.isMaximal R) B
        (E.map (Ideal.Quotient.mk 𝔪)) (by
          ext a b; have hm := hBE_mod a b; rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub] at hm
          simpa [Matrix.mul_apply, Matrix.one_apply, sub_eq_zero] using hm)
    rcases hB_unit with ⟨Bu, hBu⟩; let Binv : Matrix (Fin 4) (Fin 4) R := (Bu⁻¹ : _)
    have hBinv : Binv * B = 1 := by simpa [Binv, hBu] using Bu.inv_mul
    have hBBinv : B * Binv = 1 := _root_.mul_eq_one_comm.mp hBinv
    have hzero03 : ∀ z ∈ I, (∀ m : Fin 4, z.toFun (Fin.natAdd 4 m) = 0) → z = 0 :=
      fun z hz h47 ↦ by
        let c : Fin 4 → R := fun j ↦ u.repr ⟨z, hz⟩ j
        have hzc : z = ∑ j : Fin 4, c j • (u j : W2Full R) := by
          dsimp only [c]; simp_rw [← Submodule.coe_smul, ← Submodule.coe_sum, u.sum_repr]
        have hcB : c ᵥ* B = 0 := funext fun m ↦ by
          have hm := congrArg (fun t : W2Full R ↦ t.toFun (Fin.natAdd 4 m)) hzc
          rw [h47 m, w2Full_toFun_sum] at hm
          simpa [Matrix.vecMul, dotProduct, B] using hm.symm
        have hc0 : c = 0 := by
          rw [← Matrix.vecMul_one c, ← hBBinv, ← Matrix.vecMul_vecMul, hcB, Matrix.zero_vecMul]
        simp [hzc, hc0]
    refine submodule_eq_span_of_basis_subset_mem (w2FullBasis R) I u (Fin.natAdd 4)
      (Fin.natAdd_injective 4 4) fun j ↦ ?_
    let wj : W2Full R := ∑ k : Fin 4, Binv j k • (u k : W2Full R)
    have hwj_mem : wj ∈ I := Submodule.sum_mem I fun k _ ↦ I.smul_mem _ (u k).2
    have hwj03 : ∀ i : Fin 4, wj.toFun (Fin.castAdd 4 i) = 0 := fun i ↦ by
      have hy0 := hzero03 _ (leftIdeal_coord03_smul_mem hI hwj_mem i 0) fun m ↦ by
        simp only [W2Full.smul_toFun, w2FullBasis_toFun]
        rw [ite_eq_right (Fin.ext_iff.not.mpr (by simp)), mul_zero]
      simpa using congrArg (fun z : W2Full R ↦ z.toFun 0) hy0
    have hwj_eq : wj = w2FullBasis R (Fin.natAdd 4 j) := by
      ext k; rcases fin8_lt4_or_ge4 k with ⟨i, rfl⟩ | ⟨m, rfl⟩
      · simp [hwj03 i, w2FullBasis_toFun, Fin.ext_iff]; omega
      · have h1 := congrFun (congrFun hBinv j) m
        simp only [Matrix.mul_apply, Matrix.one_apply, B, Matrix.of_apply] at h1
        simpa [wj, w2Full_toFun_sum, w2FullBasis_toFun, Fin.ext_iff] using h1
    exact hwj_eq ▸ hwj_mem

private lemma span47_nilpotent_coord4_eq_zero {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (k : Fin 8)
    (hy : θ (w2FullBasis R k) ∈ w2FullSpan47 R) (hL1 : w2FullLambda1 (θ (w2FullBasis R k)) = 0)
    (hL2 : w2FullLambda2 (θ (w2FullBasis R k)) = 0)
    (hsq : θ (w2FullBasis R k) * θ (w2FullBasis R k) = 0) :
    (θ (w2FullBasis R k)).toFun 4 = 0 ∧ (θ (w2FullBasis R k)).toFun 7 = 0 := by
  generalize hy_eq : θ (w2FullBasis R k) = y at hy hL1 hL2 hsq
  obtain ⟨m0, m1, m2, m3⟩ := span47_coords hy
  have hm8 : y.toFun 7 = -(3 * y.toFun 4) := eq_neg_of_add_eq_zero_right (mul4_0 hL1)
  simp only [w2FullLambda2, m0, m1, m2, hm8, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
    sub_zero] at hL2
  have hm4sq : y.toFun 4 ^ 2 = 0 := mul48_0 (by linear_combination -hL2)
  have kd5 := congrArg (fun z : W2Full R ↦ z.toFun 5) hsq
  have kd6 := congrArg (fun z : W2Full R ↦ z.toFun 6) hsq
  simp only [W2Full.mul_toFun_five, W2Full.mul_toFun_six, W2Full.zero_toFun, m0, m2, hm8]
    at kd5 kd6
  have hm45 : y.toFun 4 * y.toFun 5 = 0 := mul4_0 (by linear_combination kd5 - kd6)
  have hm46 : y.toFun 4 * y.toFun 6 = 0 := by linear_combination -kd5 + hm45
  have hm4θ : θ (y.toFun 4 • w2FullBasis R k) = 0 := by
    rw [w2Aut_smul, hy_eq]; apply w2Full_ext8 <;>
      simp only [m0, m1, m2, m3, hm8, W2Full.smul_toFun, W2Full.zero_toFun, mul_zero] <;>
      first | linear_combination hm4sq | linear_combination hm45 |
        linear_combination hm46 | linear_combination -3 * hm4sq
  have hm4 : y.toFun 4 = 0 := by
    have h0 := θ.toEquiv.injective (hm4θ.trans (w2Aut_zero θ).symm)
    simpa [w2FullBasis_toFun] using congrArg (fun z : W2Full R ↦ z.toFun k) h0
  exact ⟨hm4, by rw [hm8, hm4, mul_zero, neg_zero]⟩

private theorem w2FullAut_e1_ne_mem_span47_of_e0 {R : Type*} [CommRing R] [Nontrivial R]
    [Invertible (2 : R)] [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R))
    (he0 : θ (w2FullBasis R 0) ∈ w2FullSpan47 R) (he1 : θ (w2FullBasis R 1) ∈ w2FullSpan47 R) :
    False := by
  let e := w2FullBasis R
  have hL1_0 := w2FullLambda1_aut_invariant θ (e 0)
  have hL2_0 := w2FullLambda2_aut_invariant θ (e 0)
  have hsq0 : θ (e 0) * θ (e 0) + (1 : R) • θ (e 0) = 0 :=
    w2Aut_mul_add_smul θ (by ext k; fin_cases k <;> simp [e])
  generalize hy0 : θ (e 0) = y0 at he0 hL1_0 hL2_0 hsq0
  obtain ⟨l0, l1, l2, l3⟩ := span47_coords he0
  simp only [w2FullLambda1, e, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero]
    at hL1_0
  have hl8 : y0.toFun 7 = -(3 * y0.toFun 4) := eq_neg_of_add_eq_zero_right (mul4_0 hL1_0)
  simp only [w2FullLambda2, l0, l1, l2, hl8, e, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, mul_one, one_pow] at hL2_0
  have h4l5sq : 4 * y0.toFun 4 ^ 2 = 1 := sub_eq_zero.mp (mul12_0 (by linear_combination -hL2_0))
  have hc4 := congrArg (fun z : W2Full R ↦ z.toFun 4) hsq0
  have hc5 := congrArg (fun z : W2Full R ↦ z.toFun 5) hsq0
  simp only [W2Full.add_toFun, W2Full.mul_toFun_four, W2Full.mul_toFun_five, W2Full.smul_toFun,
    one_mul, W2Full.zero_toFun, l0, l1, l2, hl8] at hc4 hc5
  have h2l5 : 2 * y0.toFun 4 = 1 := by linear_combination 2 * hc4 + h4l5sq
  have hl5 : y0.toFun 4 = ⅟(2 : R) := by
    rw [← one_mul (y0.toFun 4), ← invOf_mul_self (2 : R), mul_assoc, h2l5, mul_one]
  have hl7 : y0.toFun 6 = 3 * y0.toFun 5 := by
    linear_combination -2 * hc5 + (y0.toFun 5 - y0.toFun 6) * h2l5
  have hθ0 : y0 = ⅟(2 : R) • e 4 + y0.toFun 5 • e 5 +
      (3 * y0.toFun 5) • e 6 - (3 * ⅟(2 : R)) • e 7 := by
    apply w2Full_ext8 <;> simp [e, l0, l1, l2, l3, hl5, hl7, hl8]
  have hL1_1 : w2FullLambda1 (θ (e 1)) = 0 := by
    rw [w2FullLambda1_aut_invariant]; simp [w2FullLambda1, e]
  have hL2_1 : w2FullLambda2 (θ (e 1)) = 0 := by
    rw [w2FullLambda2_aut_invariant]; simp [w2FullLambda2, e]
  have he1sq : θ (e 1) * θ (e 1) = 0 := w2Aut_mul_eq_zero θ (by ext k; fin_cases k <;> simp [e])
  obtain ⟨hm5, hm8⟩ := span47_nilpotent_coord4_eq_zero θ 1 he1 hL1_1 hL2_1 he1sq
  obtain ⟨m0, m1, m2, m3⟩ := span47_coords he1
  have hθ1 : θ (e 1) = (θ (e 1)).toFun 5 • e 5 + (θ (e 1)).toFun 6 • e 6 := by
    apply w2Full_ext8 <;> simp [e, m0, m1, m2, m3, hm5, hm8]
  have he01 : y0 * θ (e 1) + (3 : R) • θ (e 1) = 0 :=
    hy0 ▸ w2Aut_mul_add_smul θ (by ext k; fin_cases k <;> simp [e])
  rw [hθ0, hθ1] at he01; have h2 : (2 : R) * ⅟(2 : R) = 1 := mul_invOf_self 2
  have hm6 : (θ (e 1)).toFun 5 = 0 := mul4_0 <| by
    have hf5 := congrArg (fun z : W2Full R ↦ z.toFun 5) he01
    simp [e] at hf5; linear_combination hf5 - (θ (e 1)).toFun 5 * h2
  have hm7 : (θ (e 1)).toFun 6 = 0 := mul4_0 <| by
    have hf6 := congrArg (fun z : W2Full R ↦ z.toFun 6) he01
    simp [e] at hf6; linear_combination hf6 - (θ (e 1)).toFun 6 * h2
  have hz1 : e 1 = 0 := θ.toEquiv.injective
    ((by rw [hθ1, hm6, hm7]; simp : θ (e 1) = 0).trans (w2Aut_zero θ).symm)
  exact one_ne_zero (by simpa [e] using congrArg (fun z : W2Full R ↦ z.toFun 1) hz1 : (1 : R) = 0)

/-- Over a field `K` (`char K ≠ 2, 3`), every automorphism of $W(2)_K$ fixes `w2FullSpan03 K`. -/
theorem w2FullAut_map_span03_eq_self_field {K : Type*} [Field K] [Invertible (2 : K)]
    [Invertible (3 : K)] (θ : NonUnitalAlgAut K (W2Full K)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan03 K) =
      w2FullSpan03 K := by
  let I := Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan03 K)
  have hli : LinearIndependent K (fun i : Fin 4 ↦ w2FullBasis K (Fin.castAdd 4 i)) :=
    (w2FullBasis K).linearIndependent.comp (Fin.castAdd 4) (Fin.castAdd_injective 4 4)
  have hdim : Module.finrank K I = 4 := by
    rw [LinearEquiv.finrank_map_eq, w2FullSpan03, finrank_span_eq_card hli, Fintype.card_fin]
  rcases w2Full_dim4_leftIdeal_eq_span03_or_span47_field I
      (map_aut_isLeftIdeal θ (w2FullSpan03 K) w2FullSpan03_isLeftIdeal) hdim with h03 | h47
  · exact h03
  · exact False.elim (w2FullAut_e1_ne_mem_span47_of_e0 θ
      (h47 ▸ Submodule.mem_map.mpr ⟨w2FullBasis K 0, Submodule.subset_span ⟨0, rfl⟩, rfl⟩)
      (h47 ▸ Submodule.mem_map.mpr ⟨w2FullBasis K 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩))

private def w2FullRowLin {R : Type*} [CommRing R] (M : Matrix (Fin 8) (Fin 8) R) :
    W2Full R →ₗ[R] W2Full R where
  toFun x := ⟨fun k ↦ ∑ i : Fin 8, x.toFun i * M i k⟩
  map_add' _ _ := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext k; simp [Finset.mul_sum, mul_assoc]
private lemma w2FullRowLin_comp {R : Type*} [CommRing R] (M N : Matrix (Fin 8) (Fin 8) R)
    (x : W2Full R) : w2FullRowLin M (w2FullRowLin N x) = w2FullRowLin (N * M) x := by
  ext k; simp only [w2FullRowLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma w2FullRowLin_one {R : Type*} [CommRing R] (x : W2Full R) :
    w2FullRowLin (1 : Matrix (Fin 8) (Fin 8) R) x = x := by
  ext k; simp [w2FullRowLin, Matrix.one_apply]

/-- Base change of an automorphism `θ : NonUnitalAlgAut R (W2Full R)` along `f : R →+* S`. -/
noncomputable def w2FullAutBaseChange {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (θ : NonUnitalAlgAut R (W2Full R)) : NonUnitalAlgAut S (W2Full S) :=
  let P := (θ.rowMat (w2FullBasis R)).map f; let Q := (θ⁻¹.rowMat (w2FullBasis R)).map f
  have hPQ : P * Q = 1 := by
    rw [← Matrix.map_mul, θ.rowMat_mul_inv, Matrix.map_one f (map_zero f) (map_one f)]
  have hQP : Q * P = 1 := by
    rw [← Matrix.map_mul, θ.rowMat_inv_mul, Matrix.map_one f (map_zero f) (map_one f)]
  let mp : W2Full R → W2Full S := fun x ↦ ⟨fun i ↦ f (x.toFun i)⟩
  have hbridge : ∀ z : W2Full R, w2FullRowLin P (mp z) = mp (θ z) := fun z ↦ by
    ext k
    have hθz : (θ z).toFun k = ∑ i : Fin 8, z.toFun i * θ.rowMat (w2FullBasis R) i k := by
      conv_lhs => rw [w2Full_eq_sum_basis z]
      change (θ.toEquiv (∑ i : Fin 8, z.toFun i • w2FullBasis R i)).toFun k = _
      rw [map_sum, w2Full_toFun_sum]; simp [map_smul, NonUnitalAlgAut.rowMat_apply]
    simp [w2FullRowLin, mp, hθz, map_sum, P]
  ⟨{ toFun := w2FullRowLin P, invFun := w2FullRowLin Q
     left_inv := fun _ ↦ by rw [w2FullRowLin_comp, hPQ, w2FullRowLin_one]
     right_inv := fun _ ↦ by rw [w2FullRowLin_comp, hQP, w2FullRowLin_one]
     map_add' := (w2FullRowLin P).map_add, map_smul' := (w2FullRowLin P).map_smul
     map_mul' := fun x y ↦ by
       have hm : ∀ a b : W2Full R, mp (a * b) = mp a * mp b := fun _ _ ↦ by
         ext i; fin_cases i <;> simp [mp, map_sub, map_add, map_neg, map_mul, map_ofNat]
       have hb : ∀ i : Fin 8, mp (w2FullBasis R i) = w2FullBasis S i := fun i ↦ by
         ext k; simp [mp, w2FullBasis_toFun]
       have hbmul : ∀ i j : Fin 8, w2FullRowLin P (w2FullBasis S i * w2FullBasis S j) =
           w2FullRowLin P (w2FullBasis S i) * w2FullRowLin P (w2FullBasis S j) := fun i j ↦ by
         rw [← hb i, ← hb j, ← hm, hbridge, hbridge, hbridge, w2Aut_mul, hm]
       conv_lhs => rw [w2Full_eq_sum_basis x, w2Full_eq_sum_basis y]
       conv_rhs => rw [w2Full_eq_sum_basis x, w2Full_eq_sum_basis y]
       simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm,
         map_smul, hbmul] }⟩

@[simp] theorem w2FullAutBaseChange_rowMat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (θ : NonUnitalAlgAut R (W2Full R)) :
    (w2FullAutBaseChange f θ).rowMat (w2FullBasis S) = (θ.rowMat (w2FullBasis R)).map f := by
  ext i j; simp [w2FullAutBaseChange, NonUnitalAlgAut.rowMat_apply, w2FullRowLin]

private lemma w2FullAut_topLeftDet_not_mem {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) (M : Ideal R) (hM : M.IsMaximal) :
    (Matrix.of fun i j : Fin 4 ↦
      θ.rowMat (w2FullBasis R) (Fin.castAdd 4 i) (Fin.castAdd 4 j)).det ∉ M := by
  have : M.IsMaximal := hM; let : Field (R ⧸ M) := Ideal.Quotient.field M
  let π := Ideal.Quotient.mk M
  let : Invertible (2 : R ⧸ M) := ⟨π (⅟(2 : R)),
    by rw [← map_ofNat π 2, ← map_mul, invOf_mul_self, map_one],
    by rw [← map_ofNat π 2, ← map_mul, mul_invOf_self, map_one]⟩
  let : Invertible (3 : R ⧸ M) := ⟨π (⅟(3 : R)),
    by rw [← map_ofNat π 3, ← map_mul, invOf_mul_self, map_one],
    by rw [← map_ofNat π 3, ← map_mul, mul_invOf_self, map_one]⟩
  let θK := w2FullAutBaseChange π θ; let θKinv := w2FullAutBaseChange π θ⁻¹
  have hfix := w2FullAut_map_span03_eq_self_field θK
  have hmul_id : θK.rowMat (w2FullBasis (R ⧸ M)) * θKinv.rowMat (w2FullBasis (R ⧸ M)) = 1 := by
    simp only [θK, θKinv, w2FullAutBaseChange_rowMat, ← Matrix.map_mul, θ.rowMat_mul_inv]
    exact Matrix.map_one π (map_zero π) (map_one π)
  have hzero : ∀ i j : Fin 4,
      θK.rowMat (w2FullBasis (R ⧸ M)) (Fin.castAdd 4 i) (Fin.natAdd 4 j) = 0 := fun i j ↦ by
    have hm : θK (w2FullBasis (R ⧸ M) (Fin.castAdd 4 i)) ∈ w2FullSpan03 (R ⧸ M) := by
      rw [← hfix]; exact Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    simpa [NonUnitalAlgAut.rowMat_apply] using (mem_w2FullSpan03_iff _).mp hm j
  let A : Matrix (Fin 4) (Fin 4) R := Matrix.of fun i j ↦
    θ.rowMat (w2FullBasis R) (Fin.castAdd 4 i) (Fin.castAdd 4 j)
  let C : Matrix (Fin 4) (Fin 4) (R ⧸ M) := Matrix.of fun i j ↦
    θKinv.rowMat (w2FullBasis (R ⧸ M)) (Fin.castAdd 4 i) (Fin.castAdd 4 j)
  refine mat4_det_not_mem_max_of_mul_map M hM A C (by
    ext i j; have hij := congrFun (congrFun hmul_id (Fin.castAdd 4 i)) (Fin.castAdd 4 j)
    rw [Matrix.mul_apply, Fin.sum_univ_add (a := 4) (b := 4)] at hij
    have htail : (∑ k : Fin 4, θK.rowMat (w2FullBasis (R ⧸ M)) (Fin.castAdd 4 i) (Fin.natAdd 4 k) *
        θKinv.rowMat (w2FullBasis (R ⧸ M)) (Fin.natAdd 4 k) (Fin.castAdd 4 j)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hzero i k, zero_mul]
    rw [htail, add_zero] at hij; simp_rw [θK, w2FullAutBaseChange_rowMat, Matrix.map_apply] at hij
    simpa [A, C, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_castAdd] using hij)

/-- Unconditional Corollary (`main.tex:1712–1714`, first assertion): over any commutative ring `R`
with `1/2, 1/3 ∈ R`, every automorphism of $W(2)_R$ maps `w2FullSpan03 R` onto itself. -/
theorem w2FullAut_map_span03_eq_self {R : Type*} [CommRing R] [Invertible (2 : R)]
    [Invertible (3 : R)] (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan03 R) =
      w2FullSpan03 R := by
  let A : Matrix (Fin 4) (Fin 4) R :=
    Matrix.of fun i j ↦ θ.rowMat (w2FullBasis R) (Fin.castAdd 4 i) (Fin.castAdd 4 j)
  have hunit_det : IsUnit A.det := by
    rw [← Ideal.span_singleton_eq_top]; by_contra hnt
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
    exact w2FullAut_topLeftDet_not_mem θ M hM (hle (Ideal.subset_span (Set.mem_singleton _)))
  rcases (Matrix.isUnit_iff_isUnit_det A).mpr hunit_det with ⟨Au, hAu⟩
  let Ainv : Matrix (Fin 4) (Fin 4) R := (Au⁻¹ : (Matrix (Fin 4) (Fin 4) R)ˣ)
  have hAinv : Ainv * A = 1 := by simpa [Ainv, hAu] using Au.inv_mul
  let I := Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan03 R)
  let u : Module.Basis (Fin 4) R I :=
    (span03Basis R).map (Submodule.equivMapOfInjective _ θ.toEquiv.injective (w2FullSpan03 R))
  let x : W2Full R := ∑ i : Fin 4, Ainv 0 i • θ (w2FullBasis R (Fin.castAdd 4 i))
  have hxI : x ∈ I := Submodule.sum_mem I fun i _ ↦
    I.smul_mem _ (Submodule.mem_map.mpr ⟨_, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)
  have hx0 : x.toFun 0 = 1 := by
    have h00 := congrFun (congrFun hAinv 0) 0
    simpa [x, w2Full_toFun_sum, A, Matrix.mul_apply, Matrix.one_apply,
      NonUnitalAlgAut.rowMat_apply] using h00
  exact w2Full_rank4_leftIdeal_eq_span03_of_exists_unit I
    (map_aut_isLeftIdeal θ (w2FullSpan03 R) w2FullSpan03_isLeftIdeal) u
    ⟨x, hxI, 0, hx0 ▸ isUnit_one⟩

end RankFourLeftIdeals

/-! ### 5. Lemma `\label{lema30p}`, invariance of `span45` / `span67`, and `\eqref{cabraloca}` -/

section RankTwoAndLowerRight
variable {R : Type*} [CommRing R]

/-- Unconditional nilpotent-safe `\label{lema30p}` (`main.tex:1716–1734`): any rank-2 free left
ideal of $W(2)_R$ (`1/2, 1/3 ∈ R`) has zero coordinates in positions `0..3`. -/
theorem w2Full_rank2_leftIdeal_coord03_eq_zero [Invertible (2 : R)] [Invertible (3 : R)]
    (I : Submodule R (W2Full R)) (hI : IsLeftIdealSubmodule R I) (u : Module.Basis (Fin 2) R I) :
    ∀ x ∈ I, ∀ i : Fin 4, x.toFun (Fin.castAdd 4 i) = 0 := by
  have hvanish : ∀ r : R, (∀ j : Fin 4, r • w2FullBasis R (Fin.castAdd 4 j) ∈ I) → r = 0 := by
    intro r hr; let v0 : W2Full R := (u 0 : W2Full R); let v1 : W2Full R := (u 1 : W2Full R)
    let c : Fin 4 → Fin 2 → R := fun j k ↦ u.repr ⟨r • w2FullBasis R (Fin.castAdd 4 j), hr j⟩ k
    have hc : ∀ j : Fin 4, r • w2FullBasis R (Fin.castAdd 4 j) = c j 0 • v0 + c j 1 • v1 :=
      fun j ↦ by
        have hs := congrArg Subtype.val
          (u.sum_repr ⟨r • w2FullBasis R (Fin.castAdd 4 j), hr j⟩).symm
        rwa [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul] at hs
    have hce : ∀ (j : Fin 4) (k : Fin 8), (if Fin.castAdd 4 j = k then r else 0) =
        c j 0 * v0.toFun k + c j 1 * v1.toFun k := fun j k ↦ by
      simpa [W2Full.smul_toFun, w2FullBasis_toFun] using
        congrArg (fun z : W2Full R ↦ z.toFun k) (hc j)
    have hrd : ∀ m n : Fin 8, r * (v0.toFun m * v1.toFun n - v0.toFun n * v1.toFun m) = 0 := by
      intro m n
      have hlt : ({m, n} : Finset (Fin 8)).card <
          (Finset.univ.map ⟨Fin.castAdd 4, Fin.castAdd_injective 4 4⟩).card :=
        lt_of_le_of_lt Finset.card_le_two (by simp)
      obtain ⟨_, hmem, hmn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
      simp only [Function.Embedding.coeFn_mk, Finset.mem_insert, Finset.mem_singleton, not_or]
        at hmn
      have hm0 : c i 0 * v0.toFun m + c i 1 * v1.toFun m = 0 := by
        rw [← hce i m, ite_eq_right hmn.1]
      have hn0 : c i 0 * v0.toFun n + c i 1 * v1.toFun n = 0 := by
        rw [← hce i n, ite_eq_right hmn.2]
      have hri : r = c i 0 * v0.toFun (Fin.castAdd 4 i) + c i 1 * v1.toFun (Fin.castAdd 4 i) := by
        simpa using hce i (Fin.castAdd 4 i)
      set d := v0.toFun m * v1.toFun n - v0.toFun n * v1.toFun m
      have hd0 : d * c i 0 = 0 := by linear_combination v1.toFun n * hm0 - v1.toFun m * hn0
      have hd1 : d * c i 1 = 0 := by linear_combination v0.toFun m * hn0 - v0.toFun n * hm0
      calc r * d = (d * c i 0) * v0.toFun (Fin.castAdd 4 i) +
            (d * c i 1) * v1.toFun (Fin.castAdd 4 i) := by rw [hri]; ring
        _ = 0 := by rw [hd0, hd1]; ring
    have hru0 : ∀ n : Fin 8, r * v0.toFun n = 0 := fun n ↦ by
      have hzero : (r * v1.toFun n) • u 0 - (r * v0.toFun n) • u 1 = 0 := by
        ext1; ext m; simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero,
          W2Full.sub_toFun, W2Full.smul_toFun, W2Full.zero_toFun, v0, v1]
        linear_combination hrd m n
      simpa [u.repr_self] using congrArg (fun z : I ↦ u.repr z 1) hzero
    have hru : r • u 0 = 0 := by ext1; ext n; simpa [v0] using hru0 n
    simpa [u.repr_self] using congrArg (fun z : I ↦ u.repr z 0) hru
  exact fun x hx i ↦ hvanish _ (leftIdeal_coord03_smul_mem hI hx i)

private lemma w2FullAut_mem_span47_of_pair [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) (S : Submodule R (W2Full R))
    (hSI : IsLeftIdealSubmodule R S) (a b : Fin 8) (hab : a ≠ b)
    (hS : Submodule.span R {w2FullBasis R a, w2FullBasis R b} = S) :
    θ (w2FullBasis R a) ∈ w2FullSpan47 R ∧ θ (w2FullBasis R b) ∈ w2FullSpan47 R := by
  let s : Fin 2 → Fin 8 := ![a, b]
  have hs : Function.Injective s := fun x y h ↦ by
    fin_cases x <;> fin_cases y <;> simp [s, hab, hab.symm] at h ⊢
  have hS' : Submodule.span R (Set.range fun i : Fin 2 ↦ w2FullBasis R (s i)) = S := by
    rw [← hS]; congr 1; ext x; simp [s, Fin.exists_fin_two, eq_comm]
  let I := Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap S
  let u : Module.Basis (Fin 2) R I :=
    ((Module.Basis.span ((w2FullBasis R).linearIndependent.comp s hs)).map
      (LinearEquiv.ofEq _ _ hS')).map (Submodule.equivMapOfInjective _ θ.toEquiv.injective S)
  have h03 := w2Full_rank2_leftIdeal_coord03_eq_zero I (map_aut_isLeftIdeal θ S hSI) u
  exact ⟨(mem_w2FullSpan47_iff _).mpr (h03 _ (Submodule.mem_map.mpr
      ⟨_, hS ▸ Submodule.subset_span (Or.inl rfl), rfl⟩)),
    (mem_w2FullSpan47_iff _).mpr (h03 _ (Submodule.mem_map.mpr
      ⟨_, hS ▸ Submodule.subset_span (Or.inr rfl), rfl⟩))⟩

private lemma w2FullAut_e4_e5_formula [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    θ (w2FullBasis R 4) = w2FullBasis R 4 + (θ (w2FullBasis R 4)).toFun 5 • w2FullBasis R 5 ∧
    θ (w2FullBasis R 5) = (θ (w2FullBasis R 5)).toFun 5 • w2FullBasis R 5 := by
  obtain ⟨he4, he5⟩ := w2FullAut_mem_span47_of_pair θ (w2FullSpan45 R) w2FullSpan45_isLeftIdeal
    4 5 (by decide) rfl
  set y4 := θ (w2FullBasis R 4); set y5 := θ (w2FullBasis R 5)
  obtain ⟨a0, a1, a2, a3⟩ := span47_coords he4
  have hL1_4 : w2FullLambda1 y4 = w2FullLambda1 (w2FullBasis R 4) := w2FullLambda1_aut_invariant θ _
  have hL2_4 : w2FullLambda2 y4 = w2FullLambda2 (w2FullBasis R 4) := w2FullLambda2_aut_invariant θ _
  simp only [w2FullLambda1, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte, add_zero, mul_one] at hL1_4
  have hm8' : 3 * y4.toFun 4 + y4.toFun 7 - 3 = 0 := mul4_0 (by linear_combination hL1_4)
  have hm8 : y4.toFun 7 = 3 - 3 * y4.toFun 4 := by linear_combination hm8'
  simp only [w2FullLambda2, a0, a1, a2, hm8, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero, mul_one, one_pow] at hL2_4
  have hm5_quad : 2 * y4.toFun 4 ^ 2 - 3 * y4.toFun 4 + 1 = 0 :=
    mul24_0 (by linear_combination -hL2_4)
  have hm5_unit : IsUnit (y4.toFun 4) :=
    ⟨⟨_, 3 - 2 * y4.toFun 4, by linear_combination -hm5_quad, by linear_combination -hm5_quad⟩, rfl⟩
  have he4sq : y4 * y4 + (2 : R) • y4 = 0 :=
    w2Aut_mul_add_smul θ (by ext k; fin_cases k <;> simp)
  have hc4 := congrArg (fun z : W2Full R ↦ z.toFun 4) he4sq
  have hc5 := congrArg (fun z : W2Full R ↦ z.toFun 5) he4sq
  simp only [W2Full.add_toFun, W2Full.mul_toFun_four, W2Full.mul_toFun_five, W2Full.smul_toFun,
    W2Full.zero_toFun, a0, a1, a2, hm8] at hc4 hc5
  have hm5 : y4.toFun 4 = 1 :=
    sub_eq_zero.mp (hm5_unit.mul_right_eq_zero.mp (mul2_0 (by linear_combination -hc4)))
  have hm7 : y4.toFun 6 = 0 := by rw [hm5] at hc5; linear_combination -hc5
  have hθ4 : y4 = w2FullBasis R 4 + y4.toFun 5 • w2FullBasis R 5 := by
    apply w2Full_ext8 <;> simp [a0, a1, a2, a3, hm5, hm7, hm8]
  have hL1_5 : w2FullLambda1 (θ (w2FullBasis R 5)) = 0 := by
    rw [w2FullLambda1_aut_invariant]; simp [w2FullLambda1]
  have hL2_5 : w2FullLambda2 (θ (w2FullBasis R 5)) = 0 := by
    rw [w2FullLambda2_aut_invariant]; simp [w2FullLambda2]
  have he5sq : θ (w2FullBasis R 5) * θ (w2FullBasis R 5) = 0 :=
    w2Aut_mul_eq_zero θ (by ext k; fin_cases k <;> simp)
  obtain ⟨hl5, hl8⟩ : y5.toFun 4 = 0 ∧ y5.toFun 7 = 0 :=
    span47_nilpotent_coord4_eq_zero θ 5 he5 hL1_5 hL2_5 he5sq
  obtain ⟨b0, b1, b2, b3⟩ := span47_coords he5
  have he54 : y5 * y4 + (1 : R) • y5 = 0 :=
    w2Aut_mul_add_smul θ (by ext k; fin_cases k <;> simp)
  have hl7 : y5.toFun 6 = 0 := by
    have hc6' := congrArg (fun z : W2Full R ↦ z.toFun 6) he54; rw [hθ4] at hc6'
    simpa [b0, b2, hl5, hl8] using hc6'
  exact ⟨hθ4, by apply w2Full_ext8 <;> simp [b0, b1, b2, b3, hl5, hl7, hl8]⟩

/-- Explicit form of `θ e₅` and `θ e₆` (`main.tex:1736–1760`, 0-based `e₄, e₅`) with `λ₆ ∈ Rˣ`. -/
theorem w2FullAut_e4_e5_eq [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃ (μ₆ : R) (lam6 : Rˣ), θ (w2FullBasis R 4) = w2FullBasis R 4 + μ₆ • w2FullBasis R 5 ∧
      θ (w2FullBasis R 5) = (lam6 : R) • w2FullBasis R 5 := by
  obtain ⟨hθ4, hθ5⟩ := w2FullAut_e4_e5_formula θ; obtain ⟨_, hθ5_inv⟩ := w2FullAut_e4_e5_formula θ⁻¹
  have hcomp : (θ⁻¹ (w2FullBasis R 5)).toFun 5 * (θ (w2FullBasis R 5)).toFun 5 = 1 := by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 5) (θ.apply_inv_apply (w2FullBasis R 5))
    rw [hθ5_inv, w2Aut_smul, hθ5] at h; simpa [smul_smul] using h
  exact ⟨_, ⟨_, _, mul_comm _ ((θ (w2FullBasis R 5)).toFun 5) ▸ hcomp, hcomp⟩, hθ4, hθ5⟩

/-- Formula `\eqref{cabraloca}` (`main.tex:1762–1774`, 0-based `e₅, e₆, e₇`): `θ e₆ = λ₆ e₆` and
`θ e₇ = δ₇ e₆ + e₇` with the same unit `λ₆ ∈ Rˣ` from `θ e₅ = λ₆ e₅`. -/
theorem w2FullAut_e6_e7_eq [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    ∃ (μ₆ : R) (lam6 : Rˣ) (δ₇ : R),
      θ (w2FullBasis R 4) = w2FullBasis R 4 + μ₆ • w2FullBasis R 5 ∧
      θ (w2FullBasis R 5) = (lam6 : R) • w2FullBasis R 5 ∧
      θ (w2FullBasis R 6) = (lam6 : R) • w2FullBasis R 6 ∧
      θ (w2FullBasis R 7) = δ₇ • w2FullBasis R 6 + w2FullBasis R 7 := by
  obtain ⟨μ₆, lam6, hθ4, hθ5⟩ := w2FullAut_e4_e5_eq θ
  obtain ⟨he6, he7⟩ := w2FullAut_mem_span47_of_pair θ (w2FullSpan67 R) w2FullSpan67_isLeftIdeal
    6 7 (by decide) rfl
  set y6 := θ (w2FullBasis R 6); set y7 := θ (w2FullBasis R 7)
  obtain ⟨g0, g1, g2, g3⟩ := span47_coords he6; obtain ⟨d0, d1, d2, d3⟩ := span47_coords he7
  have he56 : θ (w2FullBasis R 5) * y6 = 0 := w2Aut_mul_eq_zero θ (by ext k; fin_cases k <;> simp)
  have hg5 : y6.toFun 4 = 0 := lam6.isUnit.mul_right_eq_zero.mp (by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 5) he56
    simp only [hθ5, W2Full.mul_toFun_five, W2Full.smul_toFun, w2FullBasis_toFun, Fin.reduceEq,
      ↓reduceIte, W2Full.zero_toFun, mul_zero, mul_one, zero_mul, add_zero, zero_sub] at h
    linear_combination -h)
  have hg8 : y6.toFun 7 = 0 := lam6.isUnit.mul_right_eq_zero.mp (by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 6) he56
    simp only [hθ5, W2Full.mul_toFun_six, W2Full.smul_toFun, w2FullBasis_toFun, Fin.reduceEq,
      ↓reduceIte, W2Full.zero_toFun, mul_zero, mul_one, zero_mul, add_zero, sub_zero] at h
    linear_combination h)
  have hL1_7 : w2FullLambda1 y7 = w2FullLambda1 (w2FullBasis R 7) := w2FullLambda1_aut_invariant θ _
  simp only [w2FullLambda1, w2FullBasis_toFun, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add]
    at hL1_7
  have hd8' : 3 * y7.toFun 4 + y7.toFun 7 - 1 = 0 := mul4_0 (by linear_combination hL1_7)
  have hd8 : y7.toFun 7 = 1 - 3 * y7.toFun 4 := by linear_combination hd8'
  have he75 : y7 * θ (w2FullBasis R 5) + (1 : R) • θ (w2FullBasis R 5) = 0 :=
    w2Aut_mul_add_smul θ (by ext k; fin_cases k <;> simp)
  have hd5 : y7.toFun 4 = 0 := mul2_0 <| lam6.isUnit.mul_right_eq_zero.mp <| by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 5) he75
    simp [hθ5, d0, d2, hd8] at h; linear_combination h
  have hd8_one : y7.toFun 7 = 1 := by rw [hd8, hd5]; ring
  have he57 : θ (w2FullBasis R 5) * y7 = y6 := by
    change θ (w2FullBasis R 5) * θ (w2FullBasis R 7) = θ (w2FullBasis R 6)
    rw [← w2Aut_mul, show w2FullBasis R 5 * w2FullBasis R 7 = w2FullBasis R 6 from by
      ext k; fin_cases k <;> simp]
  have hg6 : y6.toFun 5 = 0 := by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 5) he57; simpa [hθ5, hd5] using h.symm
  have hg7 : y6.toFun 6 = (lam6 : R) := by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 6) he57; simpa [hθ5, hd8_one] using h.symm
  have he7sq : y7 * y7 = 0 := w2Aut_mul_eq_zero θ (by ext k; fin_cases k <;> simp)
  have hd6 : y7.toFun 5 = 0 := by
    have h := congrArg (fun z : W2Full R ↦ z.toFun 5) he7sq
    simp only [W2Full.mul_toFun_five, W2Full.zero_toFun, d0, d2, hd5, hd8_one] at h
    linear_combination -h
  exact ⟨μ₆, lam6, y7.toFun 6, hθ4, hθ5,
    by apply w2Full_ext8 <;> simp [g0, g1, g2, g3, hg5, hg6, hg7, hg8],
    by apply w2Full_ext8 <;> simp [d0, d1, d2, d3, hd5, hd6, hd8_one]⟩

private lemma w2FullAut_map_pair_eq_self (θ : NonUnitalAlgAut R (W2Full R)) (a b : Fin 8)
    (hle : ∀ ψ : NonUnitalAlgAut R (W2Full R),
      ψ (w2FullBasis R a) ∈ Submodule.span R {w2FullBasis R a, w2FullBasis R b} ∧
      ψ (w2FullBasis R b) ∈ Submodule.span R {w2FullBasis R a, w2FullBasis R b}) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap
      (Submodule.span R {w2FullBasis R a, w2FullBasis R b}) =
      Submodule.span R {w2FullBasis R a, w2FullBasis R b} := by
  have hsub : ∀ ψ : NonUnitalAlgAut R (W2Full R),
      Submodule.map (NonAssocAlgebra.toLinearEquiv ψ.toEquiv).toLinearMap
        (Submodule.span R {w2FullBasis R a, w2FullBasis R b}) ≤
        Submodule.span R {w2FullBasis R a, w2FullBasis R b} := fun ψ ↦ by
    rw [Submodule.map_span, Submodule.span_le]; rintro _ ⟨_, rfl | rfl, rfl⟩
    exacts [(hle ψ).1, (hle ψ).2]
  exact le_antisymm (hsub θ) fun x hx ↦ Submodule.mem_map.mpr
    ⟨θ⁻¹ x, hsub θ⁻¹ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩), θ.apply_inv_apply x⟩

/-- Every automorphism of $W(2)_R$ (`1/2, 1/3 ∈ R`) preserves `w2FullSpan45 R`, `w2FullSpan67 R`,
and `w2FullSpan47 R`. -/
theorem w2FullAut_map_span45_eq_self [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan45 R) =
      w2FullSpan45 R :=
  w2FullAut_map_pair_eq_self θ 4 5 fun ψ ↦ by
    obtain ⟨_, _, hψ4, hψ5⟩ := w2FullAut_e4_e5_eq ψ; refine ⟨hψ4 ▸ ?_, hψ5 ▸ ?_⟩
    · exact Submodule.add_mem _ (Submodule.subset_span (Or.inl rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl))

theorem w2FullAut_map_span67_eq_self [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan67 R) =
      w2FullSpan67 R :=
  w2FullAut_map_pair_eq_self θ 6 7 fun ψ ↦ by
    obtain ⟨_, _, _, _, _, hψ6, hψ7⟩ := w2FullAut_e6_e7_eq ψ; refine ⟨hψ6 ▸ ?_, hψ7 ▸ ?_⟩
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.subset_span (Or.inr rfl))

theorem w2FullAut_map_span47_eq_self [Invertible (2 : R)] [Invertible (3 : R)]
    (θ : NonUnitalAlgAut R (W2Full R)) :
    Submodule.map (NonAssocAlgebra.toLinearEquiv θ.toEquiv).toLinearMap (w2FullSpan47 R) =
      w2FullSpan47 R := by
  have hsup : w2FullSpan47 R = w2FullSpan45 R ⊔ w2FullSpan67 R := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [w2FullSpan47, Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
      exacts [Submodule.mem_sup_left (Submodule.subset_span (Or.inl rfl)),
        Submodule.mem_sup_left (Submodule.subset_span (Or.inr rfl)),
        Submodule.mem_sup_right (Submodule.subset_span (Or.inl rfl)),
        Submodule.mem_sup_right (Submodule.subset_span (Or.inr rfl))]
    · rw [w2FullSpan45, Submodule.span_le]; rintro _ (rfl | rfl)
      exacts [Submodule.subset_span ⟨0, rfl⟩, Submodule.subset_span ⟨1, rfl⟩]
    · rw [w2FullSpan67, Submodule.span_le]; rintro _ (rfl | rfl)
      exacts [Submodule.subset_span ⟨2, rfl⟩, Submodule.subset_span ⟨3, rfl⟩]
  rw [hsup, Submodule.map_sup, w2FullAut_map_span45_eq_self, w2FullAut_map_span67_eq_self]

end RankTwoAndLowerRight

end Papers.arxiv_2301_00388
